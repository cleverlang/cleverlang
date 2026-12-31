#!/usr/bin/env python3
"""Generates src/x64_selftest.clvr (a list of MIR instructions with physical registers, emitted by
the real x86-64 emitter) and tests/x64_selftest.expect (the Intel-syntax disassembly each must
have). scripts/test_x64_enc.sh compares them using objdump as a test-only oracle."""
import os
R = {n: i for i, n in enumerate('rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15'.split())}
def x(n): return 32 + n
NONE = 0xFFFFFFFF
def sse(pfx, mp=0, imm8=None, w=0, swap=0, fixed=None):
    a = pfx | ((mp if mp else 0) << 8)
    if imm8 is not None: a |= (imm8 & 255) << 16 | (1 << 24)
    a |= w << 25 | swap << 26
    if fixed is not None: a |= (1 << 27) | (fixed << 28)
    return a
# (op name, d, a, b, c, imm, aux, expected)
T = [
 ('X_MOV', R['rbx'], R['r12'], NONE, NONE, 0, 0, 'mov rbx, r12'),
 ('X_MOVI', R['r9'], NONE, NONE, NONE, 0x12345678, 0, 'mov r9d, 0x12345678'),
 ('X_MOVI', R['rax'], NONE, NONE, NONE, 0xFFFFFFFFFFFFFFF0, 0, 'mov rax, -0x10'),
 ('X_MOVI', R['r13'], NONE, NONE, NONE, 0x123456789A, 0, 'movabs r13, 0x123456789a'),
 ('X_ALU', R['r10'], R['rdx'], NONE, NONE, 0, 1, 'add r10, rdx'),
 ('X_ALU', R['rsi'], R['rdi'], NONE, NONE, 5, 0, 'sub esi, edi'),
 ('X_ALU', R['r15'], R['r8'], NONE, NONE, 2, 1, 'adc r15, r8'),
 ('X_ALU', R['rcx'], R['rdx'], NONE, NONE, 3, 1, 'sbb rcx, rdx'),
 ('X_ALU', R['rax'], R['rbx'], NONE, NONE, 6, 1, 'xor rax, rbx'),
 ('X_ALUI', R['r13'], NONE, NONE, NONE, 1000, 0 | (5 << 4), 'sub r13d, 0x3e8'),
 ('X_ALUI', R['rdx'], NONE, NONE, NONE, 0xFFFFFFFFFFFFFFF8, 1 | (4 << 4), 'and rdx, -0x8'),
 ('X_CMP', NONE, R['rax'], R['r11'], NONE, 0, 1, 'cmp rax, r11'),
 ('X_CMPI', NONE, R['r9'], NONE, NONE, 100000, 1, 'cmp r9, 0x186a0'),
 ('X_TEST', NONE, R['rdi'], R['rdi'], NONE, 0, 1, 'test rdi, rdi'),
 ('X_BT', NONE, R['r14'], NONE, NONE, 0, 1, 'bt r14, 0x0'),
 ('X_IMUL', R['rbx'], R['r10'], NONE, NONE, 0, 1, 'imul rbx, r10'),
 ('X_IMULI', R['rax'], R['rsi'], NONE, NONE, 12345, 1, 'imul rax, rsi, 0x3039'),
 ('X_SHIFT', R['r8'], NONE, R['rcx'], NONE, 4, 3, 'shl r8, cl'),
 ('X_SHIFT', R['rax'], NONE, R['rcx'], NONE, 1, 2, 'ror eax, cl'),
 ('X_SHIFTI', R['rdx'], NONE, NONE, NONE, 13, 3 | (7 << 4), 'sar rdx, 0xd'),
 ('X_SHIFTI', R['rsi'], NONE, NONE, NONE, 3, 0 | (0 << 4), 'rol sil, 0x3'),
 ('X_SHIFTI', R['r9'], NONE, NONE, NONE, 8, 1 | (0 << 4), 'rol r9w, 0x8'),
 ('X_UNARY', R['r12'], NONE, NONE, NONE, 3, 1, 'neg r12'),
 ('X_MULDIV', R['rax'], R['rax'], R['r10'], R['rdx'], 4, 1, 'mul r10'),
 ('X_MULDIV', R['rax'], R['rax'], R['rcx'], R['rdx'], 7, 0, 'idiv ecx'),
 ('X_CQO', R['rdx'], R['rax'], NONE, NONE, 0, 1, 'cqo'),
 ('X_SETCC', R['rsi'], NONE, NONE, NONE, 2, 0, 'setb sil|movzx esi, sil'),
 ('X_CMOV', R['r11'], R['rbx'], NONE, NONE, 12, 1, 'cmovl r11, rbx'),
 ('X_MOVZX', R['rax'], R['r15'], NONE, NONE, 0, 0, 'movzx eax, r15b'),
 ('X_MOVZX', R['rcx'], R['rdx'], NONE, NONE, 0, 1 | 16 | 32, 'movsx rcx, dx'),
 ('X_MOVZX', R['r8'], R['rdi'], NONE, NONE, 0, 2 | 16, 'movsxd r8, edi'),
 ('X_MOV32', R['rbx'], R['r9'], NONE, NONE, 0, 0, 'mov ebx, r9d'),
 ('X_BSWAP', R['r13'], NONE, NONE, NONE, 0, 1, 'bswap r13'),
 ('X_BITCNT', R['rax'], R['rbx'], NONE, NONE, 0xBD, 1, 'lzcnt rax, rbx'),
 ('X_BITCNT', R['r10'], R['rsi'], NONE, NONE, 0xB8, 0, 'popcnt r10d, esi'),
 ('X_LOAD', R['rax'], R['rbx'], R['rcx'], NONE, 16, 3 | (3 << 8), 'mov rax, qword ptr [rbx + 8*rcx + 0x10]'),
 ('X_LOAD', R['r9'], R['r12'], NONE, NONE, 0, 2, 'mov r9d, dword ptr [r12]'),
 ('X_LOAD', R['rdx'], R['r13'], R['r14'], NONE, 0, 0, 'movzx edx, byte ptr [r13 + r14]'),
 ('X_LOAD', R['rsi'], R['rbp'], NONE, NONE, 0x1000, 1 | 16, 'movsx esi, word ptr [rbp + 0x1000]'),
 ('X_LOAD', x(3), R['rdi'], R['rax'], NONE, 0, 4 | 8 | (0 << 8), 'movdqu xmm3, xmmword ptr [rdi + rax]'),
 ('X_LOAD', x(10), R['rsp'], NONE, NONE, 24, 3 | 8, 'movsd xmm10, qword ptr [rsp + 0x18]'),
 ('X_STORE', NONE, R['r8'], R['rdi'], R['rdx'], 4, 2 | (2 << 8), 'mov dword ptr [rdi + 4*rdx + 0x4], r8d'),
 ('X_STORE', NONE, R['rsi'], R['rax'], NONE, 0, 0, 'mov byte ptr [rax], sil'),
 ('X_STORE', NONE, x(15), R['r12'], R['r9'], 0, 4 | 8 | (0 << 8), 'movdqu xmmword ptr [r12 + r9], xmm15'),
 ('X_STOREI', NONE, NONE, R['rbx'], NONE, 8, 3 | (7 << 16), 'mov qword ptr [rbx + 0x8], 0x7'),
 ('X_LEA', R['rax'], R['rbx'], R['rcx'], NONE, 0, 1, 'lea rax, [rbx + rcx]'),
 ('X_LEA', R['r10'], R['r13'], NONE, NONE, 0xFFFFFFFFFFFFFFFF, 0, 'lea r10d, [r13 - 0x1]'),
 ('X_LEA', R['rdx'], R['rsi'], R['r8'], NONE, 100, 1 | (2 << 8), 'lea rdx, [rsi + 4*r8 + 0x64]'),
 ('X_FMOV', x(1), x(12), NONE, NONE, 0, 0, 'movaps xmm1, xmm12'),
 ('X_SSE', x(0), x(1), NONE, NONE, 0x58, sse(0xF2), 'addsd xmm0, xmm1'),
 ('X_SSE', x(9), x(2), NONE, NONE, 0x59, sse(0xF3), 'mulss xmm9, xmm2'),
 ('X_SSE', x(4), x(5), NONE, NONE, 0xFE, sse(0x66), 'paddd xmm4, xmm5'),
 ('X_SSE', x(4), x(11), NONE, NONE, 0xD4, sse(0x66), 'paddq xmm4, xmm11'),
 ('X_SSE', x(6), x(7), NONE, NONE, 0xEF, sse(0x66), 'pxor xmm6, xmm7'),
 ('X_SSE', x(2), x(3), NONE, NONE, 0x40, sse(0x66, 2), 'pmulld xmm2, xmm3'),
 ('X_SSE', x(8), x(9), NONE, NONE, 0x3B, sse(0x66, 2), 'pminud xmm8, xmm9'),
 ('X_SSE', x(1), x(2), NONE, NONE, 0x58, 0, 'addps xmm1, xmm2'),
 ('X_SSE', x(1), x(2), NONE, NONE, 0x5E, sse(0x66), 'divpd xmm1, xmm2'),
 ('X_SSE', x(3), x(4), NONE, NONE, 0x57, 0, 'xorps xmm3, xmm4'),
 ('X_SSE', x(5), x(5), NONE, NONE, 0xF6, sse(0x66), 'psadbw xmm5, xmm5'),
 ('X_SSE', x(5), x(6), NONE, NONE, 0xF5, sse(0x66), 'pmaddwd xmm5, xmm6'),
 ('X_SSEDEF', x(0), x(1), NONE, NONE, 0x70, sse(0x66, 0, 0x4E), 'pshufd xmm0, xmm1, 0x4e'),
 ('X_SSEDEF', x(2), x(2), NONE, NONE, 0x70, sse(0xF2, 0, 0), 'pshuflw xmm2, xmm2, 0x0'),
 ('X_SSEDEF', x(3), R['rax'], NONE, NONE, 0x6E, sse(0x66), 'movd xmm3, eax'),
 ('X_SSEDEF', x(3), R['r10'], NONE, NONE, 0x6E, sse(0x66, w=1), 'movq xmm3, r10'),
 ('X_SSEDEF', R['rcx'], x(13), NONE, NONE, 0x7E, sse(0x66, w=1, swap=1), 'movq rcx, xmm13'),
 ('X_SSEDEF', x(1), R['rdx'], NONE, NONE, 0x2A, sse(0xF2, w=1), 'cvtsi2sd xmm1, rdx'),
 ('X_SSEDEF', R['r8'], x(1), NONE, NONE, 0x2C, sse(0xF2, w=1), 'cvttsd2si r8, xmm1'),
 ('X_SSEDEF', x(4), x(5), NONE, NONE, 0x51, sse(0xF2), 'sqrtsd xmm4, xmm5'),
 ('X_SSEDEF', x(4), x(5), NONE, NONE, 0x5A, sse(0xF3), 'cvtss2sd xmm4, xmm5'),
 ('X_SSEDEF', R['rax'], x(6), NONE, NONE, 0xC5, sse(0x66, 0, 3), 'pextrw eax, xmm6, 0x3'),
 ('X_SSEDEF', R['rbx'], x(7), NONE, NONE, 0x14, sse(0x66, 3, 9, swap=1), 'pextrb ebx, xmm7, 0x9'),
 ('X_SSEDEF', x(9), NONE, NONE, NONE, 0x72, sse(0x66, 0, 7, fixed=6), 'pslld xmm9, 0x7'),
 ('X_SSEDEF', x(2), NONE, NONE, NONE, 0x73, sse(0x66, 0, 25, fixed=2), 'psrlq xmm2, 0x19'),
 ('X_SSEU', x(1), R['r9'], NONE, NONE, 0x22, sse(0x66, 3, 2), 'pinsrd xmm1, r9d, 0x2'),
 ('X_SSEU', x(1), R['rsi'], NONE, NONE, 0x22, sse(0x66, 3, 1, w=1), 'pinsrq xmm1, rsi, 0x1'),
 ('X_SSEU', x(12), R['rax'], NONE, NONE, 0xC4, sse(0x66, 0, 5), 'pinsrw xmm12, eax, 0x5'),
 ('X_UCOMI', NONE, x(1), x(9), NONE, 0, 1, 'ucomisd xmm1, xmm9'),
 ('X_UCOMI', NONE, x(3), x(2), NONE, 0, 0, 'ucomiss xmm3, xmm2'),
 ('X_VEXDU', x(0), x(1), x(2), NONE, 0xB9, 2 | (1 << 8) | (1 << 10), 'vfmadd231sd xmm0, xmm1, xmm2'),
 ('X_VEXDU', x(8), x(9), x(14), NONE, 0xB8, 2 | (1 << 8), 'vfmadd231ps xmm8, xmm9, xmm14'),
 ('X_SYSCALL', NONE, NONE, NONE, NONE, 0, 7, 'syscall'),
 # operands in memory
 ('X_ALUM', R['rax'], R['rbx'], R['rcx'], NONE, 16, 1 | (0 << 4) | (3 << 8), 'add rax, qword ptr [rbx + 8*rcx + 0x10]'),
 ('X_ALUM', R['r9'], R['r13'], NONE, NONE, 0, 0 | (6 << 4), 'xor r9d, dword ptr [r13]'),
 ('X_ALUM', R['rdx'], NONE, NONE, NONE, 1, 1 | (4 << 4), 'and rdx, qword ptr [rsp + 0x28]'),
 ('X_IMULM', R['r10'], R['rbp'], R['r12'], NONE, 0, 1, 'imul r10, qword ptr [rbp + r12]'),
 ('X_CMOVM', R['rsi'], R['r12'], NONE, NONE, 8, 1 | (2 << 4), 'cmovb rsi, qword ptr [r12 + 0x8]'),
 ('X_CMPM', NONE, R['r11'], R['rdi'], NONE, 8, 1, 'cmp qword ptr [rdi + 0x8], r11'),
 ('X_CMPM', NONE, R['rax'], R['r14'], R['rdx'], 0, 0 | 2 | (2 << 8), 'cmp eax, dword ptr [r14 + 4*rdx]'),
 ('X_CMPMI', NONE, NONE, R['rbx'], NONE, 32, 1 | (0x7F << 16), 'cmp qword ptr [rbx + 0x20], 0x7f'),
 ('X_CMPMI', NONE, NONE, R['r15'], R['rax'], 0, 0 | (100000 << 16), 'cmp dword ptr [r15 + rax], 0x186a0'),
 ('X_CMPMI', NONE, NONE, R['r8'], R['rsi'], 1, 2 | (0x5C << 16), 'cmp byte ptr [r8 + rsi + 0x1], 0x5c'),
 # on bytes
 ('X_ALU', R['rsi'], R['r9'], NONE, NONE, 1, 2, 'or sil, r9b'),
 ('X_ALUI', R['rdi'], NONE, NONE, NONE, 1, 2 | (6 << 4), 'xor dil, 0x1'),
 ('X_TEST', NONE, R['rbp'], R['rbp'], NONE, 0, 2, 'test bpl, bpl'),
 ('X_SETCC', R['rax'], NONE, NONE, NONE, 3, 2, 'setae al'),
 ('X_MOVI', R['r12'], NONE, NONE, NONE, 0, 1, 'xor r12d, r12d'),
]
# the same through dropRexX: what stays, and what goes
D = [
 ('X_ALU', R['rcx'], R['rsi'], NONE, NONE, 0, 0, 'add ecx, esi'),
 ('X_ALU', R['rsi'], R['rax'], NONE, NONE, 1, 2, 'or sil, al'),
 ('X_ALU', R['rcx'], R['rax'], NONE, NONE, 1, 2, 'or cl, al'),
 ('X_ALUI', R['rdi'], NONE, NONE, NONE, 1, 2 | (6 << 4), 'xor dil, 0x1'),
 ('X_TEST', NONE, R['rbp'], R['rbp'], NONE, 0, 2, 'test bpl, bpl'),
 ('X_MOVI', R['rdi'], NONE, NONE, NONE, 5, 0, 'mov edi, 0x5'),
 ('X_MOVZX', R['rax'], R['rsi'], NONE, NONE, 0, 0, 'movzx eax, sil'),
 ('X_MOVZX', R['rax'], R['rbx'], NONE, NONE, 0, 0, 'movzx eax, bl'),
 ('X_STORE', NONE, R['rdi'], R['rax'], NONE, 0, 0, 'mov byte ptr [rax], dil'),
 ('X_STORE', NONE, R['rdx'], R['rax'], NONE, 0, 1, 'mov word ptr [rax], dx'),
 ('X_LOAD', R['rdx'], R['rsi'], R['rdi'], NONE, 0, 0, 'movzx edx, byte ptr [rsi + rdi]'),
 ('X_SHIFTI', R['rsi'], NONE, NONE, NONE, 3, 0 | (0 << 4), 'rol sil, 0x3'),
 ('X_CMPMI', NONE, NONE, R['rsi'], NONE, 0, 2 | (0xA << 16), 'cmp byte ptr [rsi], 0xa'),
 ('X_SSE', x(4), x(5), NONE, NONE, 0xFE, sse(0x66), 'paddd xmm4, xmm5'),
 ('X_SSE', x(4), x(11), NONE, NONE, 0xFE, sse(0x66), 'paddd xmm4, xmm11'),
 ('X_LEA', R['rax'], R['rbx'], R['rcx'], NONE, 0, 1, 'lea rax, [rbx + rcx]'),
]
here = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
src = ['package nat\n\n// Generated by scripts/gen/gen_x64_selftest.py: a fixed list of MIR instructions (physical\n'
       '// registers) emitted by the real x86-64 emitter; scripts/test_x64_enc.sh disassembles the result\n'
       '// with objdump (test-only oracle) and compares with tests/x64_selftest.expect.\n\n'
       'partial fun x64SelfTest(m: &mut M, o: &mut Obj) {\n  var mf = newMf()\n  setupX64(mf)\n  val b = mf.beginBlock(0u32)\n']
for (op, d, a, b, c, imm, aux, exp) in T + D:
    sh = {'X_MULDIV': 'SH_DEF2', 'X_STORE': 'SH_USE', 'X_STOREI': 'SH_USE', 'X_CMP': 'SH_USE', 'X_CMPI': 'SH_USE', 'X_TEST': 'SH_USE',
          'X_BT': 'SH_USE', 'X_CMPM': 'SH_USE', 'X_CMPMI': 'SH_USE', 'X_UCOMI': 'SH_USE', 'X_SYSCALL': 'SH_SYS'}.get(op, 'SH_DEF')
    src.append('  val i%d = mf.add(%s, %s, %du32, %du32, %du32, %du32, 0x%Xu64, 0x%Xu64)\n' % (len(src), op, sh, d, a, b, c, imm, aux))
src.append('  mf.endBlock(b)\n  var fr = Frame(Buf<U64>())\n  for (k in 0u64 until FR_SPILLOFF) { fr.v.push(0u64) }\n'
           '  fr.v.push(0x20u64)\n  fr.v.push(0x28u64)\n'
           '  var g = Buf<U32>()\n  var brAt = Buf<U64>()\n  var brBlk = Buf<U32>()\n'
           '  for (i in 0u64 until mf.mOp.len) {\n    val at = o.text.len\n    emitX64Inst(m, mf, o, i, fr, g, brAt, brBlk)\n'
           '    if (i >= %du64) { dropRexX(mf, o, i, at) }\n  }\n}\n' % len(T))
open(os.path.join(here, 'src/x64_selftest.clvr'), 'w').write(''.join(src))
os.makedirs(os.path.join(here, 'tests'), exist_ok=True)
exp = []
for t in T + D: exp.extend(t[7].split('|'))
open(os.path.join(here, 'tests/x64_selftest.expect'), 'w').write('\n'.join(exp) + '\n')
