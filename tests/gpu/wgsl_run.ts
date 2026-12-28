// Dispatch compute shaders of `clever wgsl` on a WebGPU device, one workgroup each.
//   deno run --unstable-webgpu --allow-read tests/gpu/wgsl_run.ts JOBS.json
// JOBS: [{ shader, entry, buffers: [[u32, ...], ...] }], buffer i at binding i. Prints the buffers
// after each job as JSON. Exit code 1 on a WebGPU error, 2 without a device.
const jobs = JSON.parse(await Deno.readTextFile(Deno.args[0]));
const adapter = await navigator.gpu?.requestAdapter();
if (!adapter) Deno.exit(2);
const dev = await adapter.requestDevice();
const U = GPUBufferUsage;
const results: number[][][] = [];
for (const job of jobs) {
  dev.pushErrorScope("validation");
  const module = dev.createShaderModule({ code: await Deno.readTextFile(job.shader) });
  const pipeline = dev.createComputePipeline({ layout: "auto", compute: { module, entryPoint: job.entry } });
  const storage = job.buffers.map((words: number[]) => {
    const b = dev.createBuffer({ size: 4 * words.length, usage: U.STORAGE | U.COPY_DST | U.COPY_SRC });
    dev.queue.writeBuffer(b, 0, new Uint32Array(words));
    return b;
  });
  const back = storage.map((b: GPUBuffer) => dev.createBuffer({ size: b.size, usage: U.COPY_DST | U.MAP_READ }));
  const enc = dev.createCommandEncoder(), pass = enc.beginComputePass();
  pass.setPipeline(pipeline);
  pass.setBindGroup(0, dev.createBindGroup({
    layout: pipeline.getBindGroupLayout(0),
    entries: storage.map((buffer: GPUBuffer, binding: number) => ({ binding, resource: { buffer } })),
  }));
  pass.dispatchWorkgroups(1);
  pass.end();
  storage.forEach((b: GPUBuffer, i: number) => enc.copyBufferToBuffer(b, 0, back[i], 0, b.size));
  dev.queue.submit([enc.finish()]);
  const error = await dev.popErrorScope();
  if (error) {
    console.error(`${job.shader}: ${error.message}`);
    Deno.exit(1);
  }
  const after: number[][] = [];
  for (const b of back) {
    await b.mapAsync(GPUMapMode.READ);
    after.push([...new Uint32Array(b.getMappedRange())]);
  }
  results.push(after);
}
console.log(JSON.stringify(results));
Deno.exit(0);
