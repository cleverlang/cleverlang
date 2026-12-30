import NatIR.Arm64Step
import NatIR.X64Step

/-! Kernel-checked conformance with words and bytes assembled by Clang, independently of the
encoders, and short programs run through fetch, decode, and execute. -/

namespace NatIR.Arm64.Machine

-- add x3, x4, x5, lsl #7
example : decode 0x8b051c83#32 = some (.addSub .add false .x 3 4 5 .lsl 7) ∧
    encode (.addSub .add false .x 3 4 5 .lsl 7) = 0x8b051c83#32 := by decide
-- subs w1, w2, w3, asr #31
example : decode 0x6b837c41#32 = some (.addSub .sub true .w 1 2 3 .asr 31) ∧
    encode (.addSub .sub true .w 1 2 3 .asr 31) = 0x6b837c41#32 := by decide
-- cmp x9, x10
example : decode 0xeb0a013f#32 = some (cmpReg .x 9 10) ∧
    encode (cmpReg .x 9 10) = 0xeb0a013f#32 := by decide
-- cmp w9, #17
example : decode 0x7100453f#32 = some (cmpImm .w 9 17) ∧
    encode (cmpImm .w 9 17) = 0x7100453f#32 := by decide
-- add sp, sp, #32
example : decode 0x910083ff#32 = some (.addSubImm .add false .x 31 31 32 false) ∧
    encode (.addSubImm .add false .x 31 31 32 false) = 0x910083ff#32 := by decide
-- sub x1, sp, #1, lsl #12
example : decode 0xd14007e1#32 = some (.addSubImm .sub false .x 1 31 1 true) ∧
    encode (.addSubImm .sub false .x 1 31 1 true) = 0xd14007e1#32 := by decide
-- adds x1, x2, #4095
example : decode 0xb13ffc41#32 = some (.addSubImm .add true .x 1 2 4095 false) ∧
    encode (.addSubImm .add true .x 1 2 4095 false) = 0xb13ffc41#32 := by decide
-- and x1, x2, x3, ror #63
example : decode 0x8ac3fc41#32 = some (.logic .and .x 1 2 3 .ror 63) ∧
    encode (.logic .and .x 1 2 3 .ror 63) = 0x8ac3fc41#32 := by decide
-- orr w1, w2, w3, lsr #5
example : decode 0x2a431441#32 = some (.logic .orr .w 1 2 3 .lsr 5) ∧
    encode (.logic .orr .w 1 2 3 .lsr 5) = 0x2a431441#32 := by decide
-- eor x30, x29, x28
example : decode 0xca1c03be#32 = some (.logic .eor .x 30 29 28 .lsl 0) ∧
    encode (.logic .eor .x 30 29 28 .lsl 0) = 0xca1c03be#32 := by decide
-- tst w4, w5
example : decode 0x6a05009f#32 = some (.logic .ands .w 31 4 5 .lsl 0) ∧
    encode (.logic .ands .w 31 4 5 .lsl 0) = 0x6a05009f#32 := by decide
-- mov x7, x8
example : decode 0xaa0803e7#32 = some (movReg .x 7 8) ∧
    encode (movReg .x 7 8) = 0xaa0803e7#32 := by decide
-- lsl x1, x2, x3
example : decode 0x9ac32041#32 = some (.shiftReg .lsl .x 1 2 3) ∧
    encode (.shiftReg .lsl .x 1 2 3) = 0x9ac32041#32 := by decide
-- lsr w1, w2, w3
example : decode 0x1ac32441#32 = some (.shiftReg .lsr .w 1 2 3) ∧
    encode (.shiftReg .lsr .w 1 2 3) = 0x1ac32441#32 := by decide
-- asr x1, x2, x3
example : decode 0x9ac32841#32 = some (.shiftReg .asr .x 1 2 3) ∧
    encode (.shiftReg .asr .x 1 2 3) = 0x9ac32841#32 := by decide
-- ror w1, w2, w3
example : decode 0x1ac32c41#32 = some (.shiftReg .ror .w 1 2 3) ∧
    encode (.shiftReg .ror .w 1 2 3) = 0x1ac32c41#32 := by decide
-- lsl x1, x2, #13
example : decode 0xd373c841#32 = some (.shiftImm .lsl .x 1 2 13) ∧
    encode (.shiftImm .lsl .x 1 2 13) = 0xd373c841#32 := by decide
-- lsl w1, w2, #31
example : decode 0x53010041#32 = some (.shiftImm .lsl .w 1 2 31) ∧
    encode (.shiftImm .lsl .w 1 2 31) = 0x53010041#32 := by decide
-- lsr x1, x2, #63
example : decode 0xd37ffc41#32 = some (.shiftImm .lsr .x 1 2 63) ∧
    encode (.shiftImm .lsr .x 1 2 63) = 0xd37ffc41#32 := by decide
-- lsr w1, w2, #3
example : decode 0x53037c41#32 = some (.shiftImm .lsr .w 1 2 3) ∧
    encode (.shiftImm .lsr .w 1 2 3) = 0x53037c41#32 := by decide
-- asr w1, w2, #9
example : decode 0x13097c41#32 = some (.shiftImm .asr .w 1 2 9) ∧
    encode (.shiftImm .asr .w 1 2 9) = 0x13097c41#32 := by decide
-- asr x1, x2, #40
example : decode 0x9368fc41#32 = some (.shiftImm .asr .x 1 2 40) ∧
    encode (.shiftImm .asr .x 1 2 40) = 0x9368fc41#32 := by decide
-- mul x1, x2, x3
example : decode 0x9b037c41#32 = some (mul .x 1 2 3) ∧
    encode (mul .x 1 2 3) = 0x9b037c41#32 := by decide
-- madd w1, w2, w3, w4
example : decode 0x1b031041#32 = some (.madd .w 1 2 3 4) ∧
    encode (.madd .w 1 2 3 4) = 0x1b031041#32 := by decide
-- movz x1, #0xbeef, lsl #48
example : decode 0xd2f7dde1#32 = some (.wide .movz .x 1 0xbeef 3) ∧
    encode (.wide .movz .x 1 0xbeef 3) = 0xd2f7dde1#32 := by decide
-- movn w1, #5
example : decode 0x128000a1#32 = some (.wide .movn .w 1 5 0) ∧
    encode (.wide .movn .w 1 5 0) = 0x128000a1#32 := by decide
-- movk x1, #0x1234, lsl #16
example : decode 0xf2a24681#32 = some (.wide .movk .x 1 0x1234 1) ∧
    encode (.wide .movk .x 1 0x1234 1) = 0xf2a24681#32 := by decide
-- ldr x1, [x2, #32760]
example : decode 0xf97ffc41#32 = some (.ldr .dword 1 2 4095) ∧
    encode (.ldr .dword 1 2 4095) = 0xf97ffc41#32 := by decide
-- ldr w1, [sp, #4]
example : decode 0xb94007e1#32 = some (.ldr .word 1 31 1) ∧
    encode (.ldr .word 1 31 1) = 0xb94007e1#32 := by decide
-- ldrh w1, [x2, #2]
example : decode 0x79400441#32 = some (.ldr .half 1 2 1) ∧
    encode (.ldr .half 1 2 1) = 0x79400441#32 := by decide
-- ldrb w1, [x2, #3]
example : decode 0x39400c41#32 = some (.ldr .byte 1 2 3) ∧
    encode (.ldr .byte 1 2 3) = 0x39400c41#32 := by decide
-- str x1, [sp, #8]
example : decode 0xf90007e1#32 = some (.str .dword 1 31 1) ∧
    encode (.str .dword 1 31 1) = 0xf90007e1#32 := by decide
-- str wzr, [x2]
example : decode 0xb900005f#32 = some (.str .word 31 2 0) ∧
    encode (.str .word 31 2 0) = 0xb900005f#32 := by decide
-- strh w1, [x2, #6]
example : decode 0x79000c41#32 = some (.str .half 1 2 3) ∧
    encode (.str .half 1 2 3) = 0x79000c41#32 := by decide
-- strb w1, [x2, #7]
example : decode 0x39001c41#32 = some (.str .byte 1 2 7) ∧
    encode (.str .byte 1 2 7) = 0x39001c41#32 := by decide
-- b .-8
example : decode 0x17fffffe#32 = some (.b (-2)) ∧
    encode (.b (-2)) = 0x17fffffe#32 := by decide
-- bl .+4096
example : decode 0x94000400#32 = some (.bl 1024) ∧
    encode (.bl 1024) = 0x94000400#32 := by decide
-- b.eq .-12
example : decode 0x54ffffa0#32 = some (.bcond .eq (-3)) ∧
    encode (.bcond .eq (-3)) = 0x54ffffa0#32 := by decide
-- b.ne .-12
example : decode 0x54ffffa1#32 = some (.bcond .ne (-3)) ∧
    encode (.bcond .ne (-3)) = 0x54ffffa1#32 := by decide
-- b.hs .-12
example : decode 0x54ffffa2#32 = some (.bcond .hs (-3)) ∧
    encode (.bcond .hs (-3)) = 0x54ffffa2#32 := by decide
-- b.lo .-12
example : decode 0x54ffffa3#32 = some (.bcond .lo (-3)) ∧
    encode (.bcond .lo (-3)) = 0x54ffffa3#32 := by decide
-- b.mi .-12
example : decode 0x54ffffa4#32 = some (.bcond .mi (-3)) ∧
    encode (.bcond .mi (-3)) = 0x54ffffa4#32 := by decide
-- b.pl .-12
example : decode 0x54ffffa5#32 = some (.bcond .pl (-3)) ∧
    encode (.bcond .pl (-3)) = 0x54ffffa5#32 := by decide
-- b.vs .-12
example : decode 0x54ffffa6#32 = some (.bcond .vs (-3)) ∧
    encode (.bcond .vs (-3)) = 0x54ffffa6#32 := by decide
-- b.vc .-12
example : decode 0x54ffffa7#32 = some (.bcond .vc (-3)) ∧
    encode (.bcond .vc (-3)) = 0x54ffffa7#32 := by decide
-- b.hi .-12
example : decode 0x54ffffa8#32 = some (.bcond .hi (-3)) ∧
    encode (.bcond .hi (-3)) = 0x54ffffa8#32 := by decide
-- b.ls .-12
example : decode 0x54ffffa9#32 = some (.bcond .ls (-3)) ∧
    encode (.bcond .ls (-3)) = 0x54ffffa9#32 := by decide
-- b.ge .-12
example : decode 0x54ffffaa#32 = some (.bcond .ge (-3)) ∧
    encode (.bcond .ge (-3)) = 0x54ffffaa#32 := by decide
-- b.lt .-12
example : decode 0x54ffffab#32 = some (.bcond .lt (-3)) ∧
    encode (.bcond .lt (-3)) = 0x54ffffab#32 := by decide
-- b.gt .-12
example : decode 0x54ffffac#32 = some (.bcond .gt (-3)) ∧
    encode (.bcond .gt (-3)) = 0x54ffffac#32 := by decide
-- b.le .-12
example : decode 0x54ffffad#32 = some (.bcond .le (-3)) ∧
    encode (.bcond .le (-3)) = 0x54ffffad#32 := by decide
-- cbz x5, .+16
example : decode 0xb4000085#32 = some (.cbz .x false 5 4) ∧
    encode (.cbz .x false 5 4) = 0xb4000085#32 := by decide
-- cbnz w5, .-16
example : decode 0x35ffff85#32 = some (.cbz .w true 5 (-4)) ∧
    encode (.cbz .w true 5 (-4)) = 0x35ffff85#32 := by decide
-- ret
example : decode 0xd65f03c0#32 = some (.ret 30) ∧
    encode (.ret 30) = 0xd65f03c0#32 := by decide
-- ret x3
example : decode 0xd65f0060#32 = some (.ret 3) ∧
    encode (.ret 3) = 0xd65f0060#32 := by decide
-- and x1, x2, #0xff
example : decode 0x92401c41#32 = some (.logicImm .and .x 1 2 1 0 7) ∧
    encode (.logicImm .and .x 1 2 1 0 7) = 0x92401c41#32 := by decide
-- orr w1, w2, #0x55555555
example : decode 0x3200f041#32 = some (.logicImm .orr .w 1 2 0 0 60) ∧
    encode (.logicImm .orr .w 1 2 0 0 60) = 0x3200f041#32 := by decide
-- eor sp, x2, #0x8000000000000001
example : decode 0xd241045f#32 = some (.logicImm .eor .x 31 2 1 1 1) ∧
    encode (.logicImm .eor .x 31 2 1 1 1) = 0xd241045f#32 := by decide
-- tst w4, #0xffff0000
example : decode 0x72103c9f#32 = some (.logicImm .ands .w 31 4 0 16 15) ∧
    encode (.logicImm .ands .w 31 4 0 16 15) = 0x72103c9f#32 := by decide
-- extr x1, x2, x3, #17
example : decode 0x93c34441#32 = some (.extr .x 1 2 3 17) ∧
    encode (.extr .x 1 2 3 17) = 0x93c34441#32 := by decide
-- extr w1, w2, w3, #31
example : decode 0x13837c41#32 = some (.extr .w 1 2 3 31) ∧
    encode (.extr .w 1 2 3 31) = 0x13837c41#32 := by decide
-- ror x1, x2, #25
example : decode 0x93c26441#32 = some (.extr .x 1 2 2 25) ∧
    encode (.extr .x 1 2 2 25) = 0x93c26441#32 := by decide
-- ror w5, w6, #7
example : decode 0x13861cc5#32 = some (.extr .w 5 6 6 7) ∧
    encode (.extr .w 5 6 6 7) = 0x13861cc5#32 := by decide
-- The immediates named above, as registers read them.
example : [bitmask .x 1 0 7, bitmask .w 0 0 60, bitmask .x 1 1 1, bitmask .w 0 16 15] =
    [some 0xff, some 0x55555555, some 0x8000000000000001, some 0xffff0000] := by decide
-- An all-ones element, a W form with N set, and a W-form EXTR amount of 32 are reserved.
example : [decode 0x9240fc41#32, decode 0x12401c41#32, decode 0x13838041#32] =
    [none, none, none] := by decide

/-- MOVZ X1, #5; MOV X0, XZR; loop: ADD X0, X0, X1; SUBS X1, X1, #1; B.NE loop;
STR X0, [SP]; LDR W2, [SP]; RET -/
private def sumCode : List (BitVec 8) :=
  [0xa1, 0x00, 0x80, 0xd2, 0xe0, 0x03, 0x1f, 0xaa, 0x00, 0x00, 0x01, 0x8b,
    0x21, 0x04, 0x00, 0xf1, 0xc1, 0xff, 0xff, 0x54, 0xe0, 0x03, 0x00, 0xf9,
    0xe2, 0x03, 0x40, 0xb9, 0xc0, 0x03, 0x5f, 0xd6]

private def run : Nat → State → Option State
  | 0, s => some s
  | n + 1, s => match step s with
    | some (.ok t) => run n t
    | _ => none

private def sumStart : State :=
  ⟨fun r => if r = 30 then 0x1000 else 0xdeadbeefdeadbeef, 32, 0, ⟨false, false, false, false⟩,
    (sumCode ++ List.replicate 8 0xff).toArray⟩

example : (run 20 sumStart).map (fun s => (s.x 0, s.x 1, s.x 2, s.pc, s.flags)) =
    some (15, 0, 15, 0x1000, ⟨false, true, true, false⟩) := by decide

end NatIR.Arm64.Machine

namespace NatIR.X64.Machine

-- movq %rsp, %rbp
example : decode [0x48#8, 0x89#8, 0xe5#8] =
    some ((.mov .qword 5 4 : Instr), []) := by decide
-- movl %r9d, %ebx
example : decode [0x44#8, 0x89#8, 0xcb#8] =
    some ((.mov .dword 3 9 : Instr), []) := by decide
-- movl $0x89abcdef, %r10d
example : decode [0x41#8, 0xba#8, 0xef#8, 0xcd#8, 0xab#8, 0x89#8] =
    some ((.movImm32 10 0x89abcdef : Instr), []) := by decide
-- movabsq $0x1122334455667788, %r11
example : decode [0x49#8, 0xbb#8, 0x88#8, 0x77#8, 0x66#8, 0x55#8, 0x44#8, 0x33#8, 0x22#8, 0x11#8] =
    some ((.movImm64 11 0x1122334455667788 : Instr), []) := by decide
-- movq $-5, %rdx
example : decode [0x48#8, 0xc7#8, 0xc2#8, 0xfb#8, 0xff#8, 0xff#8, 0xff#8] =
    some ((.movImmS 2 (-5) : Instr), []) := by decide
-- addq %r12, %rcx
example : decode [0x4c#8, 0x01#8, 0xe1#8] =
    some ((.alu .add .qword 1 12 : Instr), []) := by decide
-- addl %eax, %r13d
example : decode [0x41#8, 0x01#8, 0xc5#8] =
    some ((.alu .add .dword 13 0 : Instr), []) := by decide
-- addq $-7, %r14
example : decode [0x49#8, 0x83#8, 0xc6#8, 0xf9#8] =
    some ((.aluImm .add .qword 14 (-7) : Instr), []) := by decide
-- addl $0x12345678, %esi
example : decode [0x81#8, 0xc6#8, 0x78#8, 0x56#8, 0x34#8, 0x12#8] =
    some ((.aluImm .add .dword 6 0x12345678 : Instr), []) := by decide
-- orq %r12, %rcx
example : decode [0x4c#8, 0x09#8, 0xe1#8] =
    some ((.alu .or .qword 1 12 : Instr), []) := by decide
-- orl %eax, %r13d
example : decode [0x41#8, 0x09#8, 0xc5#8] =
    some ((.alu .or .dword 13 0 : Instr), []) := by decide
-- orq $-7, %r14
example : decode [0x49#8, 0x83#8, 0xce#8, 0xf9#8] =
    some ((.aluImm .or .qword 14 (-7) : Instr), []) := by decide
-- orl $0x12345678, %esi
example : decode [0x81#8, 0xce#8, 0x78#8, 0x56#8, 0x34#8, 0x12#8] =
    some ((.aluImm .or .dword 6 0x12345678 : Instr), []) := by decide
-- andq %r12, %rcx
example : decode [0x4c#8, 0x21#8, 0xe1#8] =
    some ((.alu .and .qword 1 12 : Instr), []) := by decide
-- andl %eax, %r13d
example : decode [0x41#8, 0x21#8, 0xc5#8] =
    some ((.alu .and .dword 13 0 : Instr), []) := by decide
-- andq $-7, %r14
example : decode [0x49#8, 0x83#8, 0xe6#8, 0xf9#8] =
    some ((.aluImm .and .qword 14 (-7) : Instr), []) := by decide
-- andl $0x12345678, %esi
example : decode [0x81#8, 0xe6#8, 0x78#8, 0x56#8, 0x34#8, 0x12#8] =
    some ((.aluImm .and .dword 6 0x12345678 : Instr), []) := by decide
-- subq %r12, %rcx
example : decode [0x4c#8, 0x29#8, 0xe1#8] =
    some ((.alu .sub .qword 1 12 : Instr), []) := by decide
-- subl %eax, %r13d
example : decode [0x41#8, 0x29#8, 0xc5#8] =
    some ((.alu .sub .dword 13 0 : Instr), []) := by decide
-- subq $-7, %r14
example : decode [0x49#8, 0x83#8, 0xee#8, 0xf9#8] =
    some ((.aluImm .sub .qword 14 (-7) : Instr), []) := by decide
-- subl $0x12345678, %esi
example : decode [0x81#8, 0xee#8, 0x78#8, 0x56#8, 0x34#8, 0x12#8] =
    some ((.aluImm .sub .dword 6 0x12345678 : Instr), []) := by decide
-- xorq %r12, %rcx
example : decode [0x4c#8, 0x31#8, 0xe1#8] =
    some ((.alu .xor .qword 1 12 : Instr), []) := by decide
-- xorl %eax, %r13d
example : decode [0x41#8, 0x31#8, 0xc5#8] =
    some ((.alu .xor .dword 13 0 : Instr), []) := by decide
-- xorq $-7, %r14
example : decode [0x49#8, 0x83#8, 0xf6#8, 0xf9#8] =
    some ((.aluImm .xor .qword 14 (-7) : Instr), []) := by decide
-- xorl $0x12345678, %esi
example : decode [0x81#8, 0xf6#8, 0x78#8, 0x56#8, 0x34#8, 0x12#8] =
    some ((.aluImm .xor .dword 6 0x12345678 : Instr), []) := by decide
-- cmpq %r12, %rcx
example : decode [0x4c#8, 0x39#8, 0xe1#8] =
    some ((.alu .cmp .qword 1 12 : Instr), []) := by decide
-- cmpl %eax, %r13d
example : decode [0x41#8, 0x39#8, 0xc5#8] =
    some ((.alu .cmp .dword 13 0 : Instr), []) := by decide
-- cmpq $-7, %r14
example : decode [0x49#8, 0x83#8, 0xfe#8, 0xf9#8] =
    some ((.aluImm .cmp .qword 14 (-7) : Instr), []) := by decide
-- cmpl $0x12345678, %esi
example : decode [0x81#8, 0xfe#8, 0x78#8, 0x56#8, 0x34#8, 0x12#8] =
    some ((.aluImm .cmp .dword 6 0x12345678 : Instr), []) := by decide
-- testq %rdi, %rdi
example : decode [0x48#8, 0x85#8, 0xff#8] =
    some ((.test .qword 7 7 : Instr), []) := by decide
-- testl %r8d, %ecx
example : decode [0x44#8, 0x85#8, 0xc1#8] =
    some ((.test .dword 1 8 : Instr), []) := by decide
-- imulq %r9, %rax
example : decode [0x49#8, 0x0f#8, 0xaf#8, 0xc1#8] =
    some ((.imul .qword 0 9 : Instr), []) := by decide
-- imull %edx, %r15d
example : decode [0x44#8, 0x0f#8, 0xaf#8, 0xfa#8] =
    some ((.imul .dword 15 2 : Instr), []) := by decide
-- shlq $13, %rax
example : decode [0x48#8, 0xc1#8, 0xe0#8, 0x0d#8] =
    some ((.shiftImm .shl .qword 0 13 : Instr), []) := by decide
-- shrl $5, %r8d
example : decode [0x41#8, 0xc1#8, 0xe8#8, 0x05#8] =
    some ((.shiftImm .shr .dword 8 5 : Instr), []) := by decide
-- sarq $63, %r9
example : decode [0x49#8, 0xc1#8, 0xf9#8, 0x3f#8] =
    some ((.shiftImm .sar .qword 9 63 : Instr), []) := by decide
-- shlq %cl, %rax
example : decode [0x48#8, 0xd3#8, 0xe0#8] =
    some ((.shiftCL .shl .qword 0 : Instr), []) := by decide
-- shrl %cl, %r8d
example : decode [0x41#8, 0xd3#8, 0xe8#8] =
    some ((.shiftCL .shr .dword 8 : Instr), []) := by decide
-- sarl %cl, %edx
example : decode [0xd3#8, 0xfa#8] =
    some ((.shiftCL .sar .dword 2 : Instr), []) := by decide
-- movq (%rdi), %rax
example : decode [0x48#8, 0x8b#8, 0x07#8] =
    some ((.load .qword 0 7 0 : Instr), []) := by decide
-- movq 16(%rsp), %r8
example : decode [0x4c#8, 0x8b#8, 0x44#8, 0x24#8, 0x10#8] =
    some ((.load .qword 8 4 16 : Instr), []) := by decide
-- movl -300(%r12), %ecx
example : decode [0x41#8, 0x8b#8, 0x8c#8, 0x24#8, 0xd4#8, 0xfe#8, 0xff#8, 0xff#8] =
    some ((.load .dword 1 12 (-300) : Instr), []) := by decide
-- movq (%r13), %rax
example : decode [0x49#8, 0x8b#8, 0x45#8, 0x00#8] =
    some ((.load .qword 0 13 0 : Instr), []) := by decide
-- movq %rsi, -8(%rbp)
example : decode [0x48#8, 0x89#8, 0x75#8, 0xf8#8] =
    some ((.store .qword 5 (-8) 6 : Instr), []) := by decide
-- movl %r10d, 4096(%rax)
example : decode [0x44#8, 0x89#8, 0x90#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8] =
    some ((.store .dword 0 4096 10 : Instr), []) := by decide
-- movq %r15, (%rsp)
example : decode [0x4c#8, 0x89#8, 0x3c#8, 0x24#8] =
    some ((.store .qword 4 0 15 : Instr), []) := by decide
-- pushq %rbp
example : decode [0x55#8] =
    some ((.push 5 : Instr), []) := by decide
-- pushq %r12
example : decode [0x41#8, 0x54#8] =
    some ((.push 12 : Instr), []) := by decide
-- popq %r12
example : decode [0x41#8, 0x5c#8] =
    some ((.pop 12 : Instr), []) := by decide
-- popq %rbx
example : decode [0x5b#8] =
    some ((.pop 3 : Instr), []) := by decide
-- retq
example : decode [0xc3#8] =
    some ((.ret : Instr), []) := by decide
-- .byte 0xe9,0xfc,0xff,0xff,0xff
example : decode [0xe9#8, 0xfc#8, 0xff#8, 0xff#8, 0xff#8] =
    some ((.jmp (-4) : Instr), []) := by decide
-- jmp .+10
example : decode [0xeb#8, 0x08#8] =
    some ((.jmp 8 : Instr), []) := by decide
-- callq .+261
example : decode [0xe8#8, 0x00#8, 0x01#8, 0x00#8, 0x00#8] =
    some ((.call 256 : Instr), []) := by decide
-- jo .-126
example : decode [0x70#8, 0x80#8] =
    some ((.jcc .o (-128) : Instr), []) := by decide
-- jo .+1006
example : decode [0x0f#8, 0x80#8, 0xe8#8, 0x03#8, 0x00#8, 0x00#8] =
    some ((.jcc .o 1000 : Instr), []) := by decide
-- jno .-126
example : decode [0x71#8, 0x80#8] =
    some ((.jcc .no (-128) : Instr), []) := by decide
-- jno .+1006
example : decode [0x0f#8, 0x81#8, 0xe8#8, 0x03#8, 0x00#8, 0x00#8] =
    some ((.jcc .no 1000 : Instr), []) := by decide
-- jb .-126
example : decode [0x72#8, 0x80#8] =
    some ((.jcc .b (-128) : Instr), []) := by decide
-- jb .+1006
example : decode [0x0f#8, 0x82#8, 0xe8#8, 0x03#8, 0x00#8, 0x00#8] =
    some ((.jcc .b 1000 : Instr), []) := by decide
-- jae .-126
example : decode [0x73#8, 0x80#8] =
    some ((.jcc .ae (-128) : Instr), []) := by decide
-- jae .+1006
example : decode [0x0f#8, 0x83#8, 0xe8#8, 0x03#8, 0x00#8, 0x00#8] =
    some ((.jcc .ae 1000 : Instr), []) := by decide
-- je .-126
example : decode [0x74#8, 0x80#8] =
    some ((.jcc .e (-128) : Instr), []) := by decide
-- je .+1006
example : decode [0x0f#8, 0x84#8, 0xe8#8, 0x03#8, 0x00#8, 0x00#8] =
    some ((.jcc .e 1000 : Instr), []) := by decide
-- jne .-126
example : decode [0x75#8, 0x80#8] =
    some ((.jcc .ne (-128) : Instr), []) := by decide
-- jne .+1006
example : decode [0x0f#8, 0x85#8, 0xe8#8, 0x03#8, 0x00#8, 0x00#8] =
    some ((.jcc .ne 1000 : Instr), []) := by decide
-- jbe .-126
example : decode [0x76#8, 0x80#8] =
    some ((.jcc .be (-128) : Instr), []) := by decide
-- jbe .+1006
example : decode [0x0f#8, 0x86#8, 0xe8#8, 0x03#8, 0x00#8, 0x00#8] =
    some ((.jcc .be 1000 : Instr), []) := by decide
-- ja .-126
example : decode [0x77#8, 0x80#8] =
    some ((.jcc .a (-128) : Instr), []) := by decide
-- ja .+1006
example : decode [0x0f#8, 0x87#8, 0xe8#8, 0x03#8, 0x00#8, 0x00#8] =
    some ((.jcc .a 1000 : Instr), []) := by decide
-- js .-126
example : decode [0x78#8, 0x80#8] =
    some ((.jcc .s (-128) : Instr), []) := by decide
-- js .+1006
example : decode [0x0f#8, 0x88#8, 0xe8#8, 0x03#8, 0x00#8, 0x00#8] =
    some ((.jcc .s 1000 : Instr), []) := by decide
-- jns .-126
example : decode [0x79#8, 0x80#8] =
    some ((.jcc .ns (-128) : Instr), []) := by decide
-- jns .+1006
example : decode [0x0f#8, 0x89#8, 0xe8#8, 0x03#8, 0x00#8, 0x00#8] =
    some ((.jcc .ns 1000 : Instr), []) := by decide
-- jl .-126
example : decode [0x7c#8, 0x80#8] =
    some ((.jcc .l (-128) : Instr), []) := by decide
-- jl .+1006
example : decode [0x0f#8, 0x8c#8, 0xe8#8, 0x03#8, 0x00#8, 0x00#8] =
    some ((.jcc .l 1000 : Instr), []) := by decide
-- jge .-126
example : decode [0x7d#8, 0x80#8] =
    some ((.jcc .ge (-128) : Instr), []) := by decide
-- jge .+1006
example : decode [0x0f#8, 0x8d#8, 0xe8#8, 0x03#8, 0x00#8, 0x00#8] =
    some ((.jcc .ge 1000 : Instr), []) := by decide
-- jle .-126
example : decode [0x7e#8, 0x80#8] =
    some ((.jcc .le (-128) : Instr), []) := by decide
-- jle .+1006
example : decode [0x0f#8, 0x8e#8, 0xe8#8, 0x03#8, 0x00#8, 0x00#8] =
    some ((.jcc .le 1000 : Instr), []) := by decide
-- jg .-126
example : decode [0x7f#8, 0x80#8] =
    some ((.jcc .g (-128) : Instr), []) := by decide
-- jg .+1006
example : decode [0x0f#8, 0x8f#8, 0xe8#8, 0x03#8, 0x00#8, 0x00#8] =
    some ((.jcc .g 1000 : Instr), []) := by decide
-- leaq 8(%rdi,%rsi,4), %rax
example : decode [0x48#8, 0x8d#8, 0x44#8, 0xb7#8, 0x08#8] =
    some ((.lea .qword 0 ⟨some 7, 6, 2, 8⟩ : Instr), []) := by decide
-- leal (%r8,%r10,2), %r9d
example : decode [0x47#8, 0x8d#8, 0x0c#8, 0x50#8] =
    some ((.lea .dword 9 ⟨some 8, 10, 1, 0⟩ : Instr), []) := by decide
-- leaq (%r13), %rcx
example : decode [0x49#8, 0x8d#8, 0x4d#8, 0x00#8] =
    some ((.lea .qword 1 ⟨some 13, 4, 0, 0⟩ : Instr), []) := by decide
-- leaq -300(%r12), %rdx
example : decode [0x49#8, 0x8d#8, 0x94#8, 0x24#8, 0xd4#8, 0xfe#8, 0xff#8, 0xff#8] =
    some ((.lea .qword 2 ⟨some 12, 4, 0, -300⟩ : Instr), []) := by decide
-- leaq 5(,%r9,8), %rbx
example : decode [0x4a#8, 0x8d#8, 0x1c#8, 0xcd#8, 0x05#8, 0x00#8, 0x00#8, 0x00#8] =
    some ((.lea .qword 3 ⟨none, 9, 3, 5⟩ : Instr), []) := by decide
-- leaq (%rsp,%rbp), %r15
example : decode [0x4c#8, 0x8d#8, 0x3c#8, 0x2c#8] =
    some ((.lea .qword 15 ⟨some 4, 5, 0, 0⟩ : Instr), []) := by decide
-- rolq $13, %rax
example : decode [0x48#8, 0xc1#8, 0xc0#8, 0x0d#8] =
    some ((.rotImm .rol .qword 0 13 : Instr), []) := by decide
-- rorl $7, %r8d
example : decode [0x41#8, 0xc1#8, 0xc8#8, 0x07#8] =
    some ((.rotImm .ror .dword 8 7 : Instr), []) := by decide
-- rolq %cl, %r9
example : decode [0x49#8, 0xd3#8, 0xc1#8] =
    some ((.rotCL .rol .qword 9 : Instr), []) := by decide
-- rorl %cl, %edx
example : decode [0xd3#8, 0xca#8] =
    some ((.rotCL .ror .dword 2 : Instr), []) := by decide

/-- MOV ECX, 5; XOR EAX, EAX; loop: ADD RAX, RCX; SUB RCX, 1; JNE loop; PUSH RAX; POP RDX; RET -/
private def sumCode : List Byte :=
  [0xb9, 0x05, 0x00, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x01, 0xc8, 0x48, 0x83,
    0xe9, 0x01, 0x75, 0xf7, 0x50, 0x5a, 0xc3]

private def run : Nat → State → Option State
  | 0, s => some s
  | n + 1, s => match step s with
    | some (.ok t) => run n t
    | _ => none

/-- The return address 0x1000 is on the stack above eight free bytes. -/
private def sumStart : State :=
  ⟨fun r => if r = rsp then 27 else 0xdeadbeefdeadbeef, 0, ⟨none, none, none, none⟩,
    (sumCode ++ List.replicate 8 0xff ++ le64 0x1000).toArray⟩

example : (run 20 sumStart).map (fun s => (s.r 0, s.r 1, s.r 2, s.r rsp, s.rip, s.flags)) =
    some (15, 0, 15, 35, 0x1000, ⟨some false, some true, some false, some false⟩) := by decide

/-- Branching on a flag that IMUL leaves undefined is a fault. -/
example : (Cond.holds .e (imulFlags (3 : BitVec 64) 5)) = none := by decide

end NatIR.X64.Machine
