import ByteCheck
import CarryData

/-! Verify the level-16 prefixes needed for the carry certificate. -/
namespace Laver.Dynamics.Cert.GuardRows

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private def row (i : Nat) := all (data.checkCell 16 (data.key i)) (data.len (data.key i))

private theorem append {a b : Nat} (p : all row a = true)
    (q : all (fun i ↦ row (a+i)) b = true) : all row (a+b) = true := by
  induction b with
  | zero => exact p
  | succ b ih =>
    rw [all,Bool.and_eq_true] at q
    rw [Nat.add_succ,all,Bool.and_eq_true]
    exact ⟨ih q.1,q.2⟩

private theorem r0 : all (fun j ↦ row (0+j)) 1024 = true := by decide +kernel
private theorem r1024 : all (fun j ↦ row (1024+j)) 1024 = true := by decide +kernel
private theorem r2048 : all (fun j ↦ row (2048+j)) 1024 = true := by decide +kernel
private theorem r3072 : all (fun j ↦ row (3072+j)) 1024 = true := by decide +kernel
private theorem r4096 : all (fun j ↦ row (4096+j)) 1024 = true := by decide +kernel
private theorem r5120 : all (fun j ↦ row (5120+j)) 1024 = true := by decide +kernel
private theorem r6144 : all (fun j ↦ row (6144+j)) 1024 = true := by decide +kernel
private theorem r7168 : all (fun j ↦ row (7168+j)) 1024 = true := by decide +kernel
private theorem r8192 : all (fun j ↦ row (8192+j)) 1024 = true := by decide +kernel
private theorem r9216 : all (fun j ↦ row (9216+j)) 1024 = true := by decide +kernel
private theorem r10240 : all (fun j ↦ row (10240+j)) 1024 = true := by decide +kernel
private theorem r11264 : all (fun j ↦ row (11264+j)) 1024 = true := by decide +kernel
private theorem r12288 : all (fun j ↦ row (12288+j)) 1024 = true := by decide +kernel
private theorem r13312 : all (fun j ↦ row (13312+j)) 543 = true := by decide +kernel

theorem valid : data.Valid 16 where
  zero := by decide +kernel
  check := by
    have h := append (a := 0) rfl r0
    have h := append h r1024
    have h := append h r2048
    have h := append h r3072
    have h := append h r4096
    have h := append h r5120
    have h := append h r6144
    have h := append h r7168
    have h := append h r8192
    have h := append h r9216
    have h := append h r10240
    have h := append h r11264
    have h := append h r12288
    have h := append h r13312
    exact h
  aligned := aligned16_ok Small.data read_small
  bound := bound16_ok

end Laver.Dynamics.Cert.GuardRows
