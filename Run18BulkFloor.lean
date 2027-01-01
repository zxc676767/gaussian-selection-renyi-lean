import Run18BarrierTail
import Rank8Cut
import Gap8Entropy

/-! A direct lower bound on the score at a least mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {a h : ℝ} {k : Fin n}

theorem bulk18_floor {s : ℝ} (hn : 0 < n) (hs : 0 < s)
    (hc : (n : ℝ) ≤ s*√(2*π)*exp (s^2/2)) :
    barrier18K n ≤ s+1 := by
  have ht : 0 < √(2*π) := by positivity
  have hu : log (√(2*π)) ≤ 1 :=
    (log_le_iff_le_exp ht).mpr (by linarith only [long_sqrt_bound,exp_one_gt_d9])
  have hx := log_le_log (Nat.cast_pos.mpr hn) hc
  rw [log_mul (mul_pos hs ht).ne' (exp_pos _).ne',log_mul hs.ne' ht.ne',log_exp] at hx
  apply le_of_sq_le_sq _ (by positivity)
  rw [barrier18_K_sq hn]
  linarith only [hx,hu,log_le_sub_one_of_pos hs]

theorem PriceSolution.bulk18_floor [NeZero n] (hs : PriceSolution a h p v) (ha : 1 < a)
    (hp : ∀ i, 0 < p i) (hk : ∀ i, p k ≤ p i) :
    barrier18K n ≤ gaussianM p v (-v k) + 1 := by
  apply Selection.bulk18_floor (NeZero.pos n) (gaussianM_pos hs.law v _)
  have hc := compact_label_bound hs.law (a := v k) (v := v) le_rfl
    (s := positiveSupport p) (fun _ hi => hi)
    (fun i _ => hs.rank_le ha (hp k) (hk i))
  rwa [support_all_iff.mp hp] at hc

end Selection
