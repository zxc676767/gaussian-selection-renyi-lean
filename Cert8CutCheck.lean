import Rates8Weights
import Cert8Witness

/-! Closed kernel validation of all rate-jump root witnesses. -/
namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

theorem cert8_sweep_member (z : ℤ) (b : ℕ) (xs : List (ℤ × ℕ)) (a : ℤ × ℕ)
    (h : a ∈ (cert8Sweep z b xs).2) : a ∈ xs := by
  induction xs generalizing b with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨c,m⟩ := x
    rw [cert8Sweep] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih _ h)
    exact h

theorem cert8_cut_kernel :
    cert8Steps.all (fun a => cert8CutTest cert8CutWitness a.1) = true := by decide +kernel

theorem cert8_cut_verified (i : ℕ) (a : ℤ × ℕ) (ha : a ∈ cert8Remaining i) :
    cert8CutTest cert8CutWitness a.1 = true :=
  List.all_eq_true.mp cert8_cut_kernel a (cert8_sweep_member (zoneTick i) 3000 cert8Steps a ha)

end Selection
