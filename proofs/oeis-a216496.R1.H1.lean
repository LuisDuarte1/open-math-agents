import OMAReductions.R_oeis_a216496_R1

/-! The twenty-fifth term of A216496 is 557.

`a 25 = Nat.nth IsTerm 24`, and `Nat.nth_count` identifies the index: `Nat.nth p (Nat.count p n) = n`
whenever `p n` holds. Both finite computations are decided in the kernel: `IsTerm 557` (557 is prime
and is not in A094383) and `Nat.count IsTerm 557 = 24` (exactly 24 smaller numbers satisfy `IsTerm`). -/

open OMA.S_oeis_a216496

theorem OMA.solution : OMA.R_oeis_a216496_R1.H1 := by
  unfold OMA.R_oeis_a216496_R1.H1
  have hterm : IsTerm 557 := by decide +kernel
  have hcount : Nat.count IsTerm 557 = 24 := by decide +kernel
  show Nat.nth IsTerm (25 - 1) = 557
  rw [show 25 - 1 = Nat.count IsTerm 557 by rw [hcount]]
  exact Nat.nth_count hterm
