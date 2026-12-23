; RUN: llc -mtriple=mipsel -mcpu=mips32r2 < %s | FileCheck %s

; A singlethread fence is selected as MEMBARRIER, which has no operands.
; OptimizeLoadStoreImm scans backwards from the ORi over it.

define i32 @ori_after_membarrier(i32 %x, ptr %p) {
; CHECK-LABEL: ori_after_membarrier:
; CHECK: ori
entry:
  store volatile i8 0, ptr %p
  fence syncscope("singlethread") seq_cst
  %r = or i32 %x, 3
  %c = icmp ult i32 %r, 100
  %q = getelementptr i8, ptr %p, i32 1
  store volatile i8 0, ptr %q
  fence syncscope("singlethread") seq_cst
  %z = zext i1 %c to i32
  ret i32 %z
}
