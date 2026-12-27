#include <arm_sme.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
__arm_new("za") __arm_locally_streaming
void probe_i8(uint32_t *out, const int8_t *a, const int8_t *b, uint64_t k) {
  svbool_t p = svwhilelt_b8((uint64_t)0, (uint64_t)64);
  svbool_t w = svwhilelt_b32((uint64_t)0, (uint64_t)16);
  svzero_za();
  for (uint64_t q=0;q<k;q+=4) {
    svmopa_za32_s8_m(0,p,p,svld1_s8(p,a+q*16),svld1_s8(p,b+q*16));
  }
  for (uint32_t r=0;r<16;r++) svst1_hor_za32(0,r,w,out+r*16);
}
__arm_new("za") __arm_locally_streaming
void probe_f32(float *out, const float *a, const float *b, uint64_t k) {
  svbool_t p = svwhilelt_b32((uint64_t)0, (uint64_t)16);
  svzero_za();
  for (uint64_t q=0;q<k;q++) svmopa_za32_f32_m(0,p,p,svld1_f32(p,a+q*16),svld1_f32(p,b+q*16));
  for (uint32_t r=0;r<16;r++) svst1_hor_za32(0,r,p,out+r*16);
}
static double sec(void) { struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+t.tv_nsec*1e-9; }
int main(void) {
  uint32_t out[256]; float of[256];
  for (uint64_t n=256;n<=1024;n*=4) {
    int8_t *a=malloc(n*n), *b=malloc(n*n); float *fa=malloc(n*n*4),*fb=malloc(n*n*4);
    for (uint64_t i=0;i<n*n;i++) {a[i]=1;b[i]=2;fa[i]=1;fb[i]=2;}
    double best=1e9;
    for (int rep=0;rep<8;rep++) {
      double start=sec();
      for (uint64_t r=0;r<n/16;r++) for (uint64_t c=0;c<n/16;c++) probe_i8(out,a+r*n*16,b+c*n*16,n);
      double dt=sec()-start;if(dt<best)best=dt;
      for(int i=0;i<256;i++)if(out[i]!=2*n)return 1;
    }
    probe_f32(of,fa,fb,n);for(int i=0;i<256;i++)if(of[i]!=2*n)return 1;
    printf("N=%llu int8 ms=%.6f GOPS=%.3f; i8/f32 exact smoke PASS\n",(unsigned long long)n,best*1e3,2.0*n*n*n/best/1e9);
    free(a);free(b);free(fa);free(fb);
  }
}
