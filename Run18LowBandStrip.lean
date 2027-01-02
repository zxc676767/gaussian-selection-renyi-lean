import Run18LowBandGap
import Run18LowBandLoss

/-! Conversion to a dimensionless score interval, retaining the input
bounds on the logarithmic odds. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j : Fin n} {a h x u : ℝ}

theorem lowband18_upper {A m k K : ℝ} (hx : 0 ≤ x) (h : x^2 ≤ 4*k)
    (hm : m ≤ x/2+A) (ha : 0 ≤ A) (hk : 0 < K) (hb : K ≤ k) :
    x*m/k ≤ 2+2*A/√K := by
  have hp := hk.trans_le hb
  have hs := sqrt_pos.mpr hp
  have h1 := (lowband18_radius hx h (le_refl k)).2
  have he : 2*A/√k*k = 2*A*√k := by
    rw [div_mul_eq_mul_div,div_eq_iff hs.ne',mul_assoc (2*A) (√k) (√k),mul_self_sqrt hp.le]
  apply le_trans _ (add_le_add le_rfl (div_le_div_of_nonneg_left
    (show 0 ≤ 2*A by positivity) (sqrt_pos.mpr hk) (sqrt_le_sqrt hb)))
  rw [div_le_iff₀ hp,add_mul,he]
  linarith only [h,mul_le_mul_of_nonneg_left hm hx,mul_le_mul_of_nonneg_right h1 ha]

theorem lowband18_lower {m k K L : ℝ} (hx : 0 ≤ x) (h : k ≤ x^2/4+L)
    (hm : x/2 ≤ m) (hl : 0 ≤ L) (hk : 0 < K) (hb : K ≤ k) :
    2-2*L/K ≤ x*m/k := by
  have hp := hk.trans_le hb
  apply le_trans (sub_le_sub_left (div_le_div_of_nonneg_left
    (show 0 ≤ 2*L by positivity) hk hb) 2)
  rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [h,mul_le_mul_of_nonneg_left hm hx]

theorem PriceSolution.lowband18_cost (hs : PriceSolution a h p v) (ha : 1 < a)
    (hn : 3 ≤ n) (hj : 0 < p j) (hli : p j < p i)
    (ho : ∀ k, k ≠ i → p k ≤ p j)
    {U : ℝ} (hu : log (p i/p j) ≤ U) :
    log (p i/p j) ≤ (v i-v j)^2/4+lowband18Loss (↑(n-1 : ℕ):ℝ) U := by
  have hi := hj.trans hli
  have hr : 0 < (↑(n-1 : ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hx := (sub_pos.mpr (hs.ordered ha hj hli)).le
  have ht := hs.lowband18_tail hi hj (fun e => hli.ne (congrArg p e.symm)) ho
  rw [← neg_sub (v i) (v j)] at ht
  have hb := lowband18_binary hr hj hx ht
  have hu' := (lowband18_radius hx (hs.lowband18_gap ha hj hli).1 hu).1
  have hm := log_le_log (by positivity) (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (1:ℝ)) hu') (show 0 ≤ (↑(n-1 : ℕ):ℝ)*√(2*π) by positivity))
  rw [log_div hi.ne' hj.ne']
  unfold lowband18Loss
  linarith only [log_nonpos hi.le (law_le_one hs.law i),hb,hm]

end Selection
