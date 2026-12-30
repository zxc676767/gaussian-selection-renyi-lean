import Sharp10Origin
import Sharp10Control

/-! Strict positivity off the double zero with an absolute radius. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}

open SharpGap

theorem sharp10V_pos (hx : |x| ≤ 0.0003) : 0 < sharp10V x := by
  have h := sharp10V_move (show |x| ≤ 0.01 by linarith only [hx])
  linarith only [sharp10V_lower,h,hx,neg_le_abs (sharp10V x-sharp10V 0)]

theorem sharp10U_strict : StrictMonoOn sharp10U (Icc (-0.0003:ℝ) 0.0003) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun z _ => (sharp10U_deriv z).continuousAt.continuousWithinAt)
  intro z hz
  rw [(sharp10U_deriv z).deriv]
  have h : z ∈ Icc (-0.0003:ℝ) 0.0003 := interior_subset hz
  exact sharp10V_pos (abs_le.mpr h)

theorem sharp10F_strict (hx : |x| ≤ 0.0003) (hne : x ≠ 0) : 0 < sharp10F x := by
  have hh : x ∈ Icc (-0.0003:ℝ) 0.0003 := abs_le.mp hx
  have h0 : (0:ℝ) ∈ Icc (-0.0003:ℝ) 0.0003 := by constructor <;> norm_num
  have hd : Continuous sharp10F :=
    continuous_iff_continuousAt.mpr (fun t => (sharp10F_deriv t).continuousAt)
  rcases lt_or_gt_of_ne hne with hx'|hx'
  · obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope sharp10F sharp10U hx'
      hd.continuousOn (fun t _ => sharp10F_deriv t)
    have hi := sharp10U_strict (show t ∈ Icc (-0.0003:ℝ) 0.0003 from
      ⟨hh.1.trans ht.1.le,ht.2.le.trans h0.2⟩) h0 ht.2
    rw [he,sharp10U_zero,div_lt_iff₀ (sub_pos.mpr hx'),zero_mul,sharp10F_zero] at hi
    linarith only [hi]
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope sharp10F sharp10U hx'
    hd.continuousOn (fun t _ => sharp10F_deriv t)
  have hi := sharp10U_strict h0 (show t ∈ Icc (-0.0003:ℝ) 0.0003 from
    ⟨h0.1.trans ht.1.le,ht.2.le.trans hh.2⟩) ht.1
  rw [he,sharp10U_zero,lt_div_iff₀ (sub_pos.mpr hx'),zero_mul,sharp10F_zero] at hi
  linarith only [hi]

theorem sharp10F_local (hx : |x| ≤ 0.0003) : 0 ≤ sharp10F x := by
  rcases eq_or_ne x 0 with rfl|hne
  · exact sharp10F_zero.ge
  exact (sharp10F_strict hx hne).le

theorem sharp10_explicit_test : Sharp9Test sharp9Kappa (triadOrder-1) 0.0003 := by
  refine ⟨by linarith only [sharp10_k.1],by linarith only [sharp10_k.2],?_⟩
  intro t ht
  exact sharp10F_local (abs_le.mpr ⟨ht.1.le,by linarith only [ht.2]⟩)

theorem sharp10_secant {i j l : Fin n} (hα : triadOrder ≤ α) (hp : Law p)
    (hn : (positiveSupport p).card = 3) (hi : 0 < p i) (hj : 0 < p j) (hl : 0 < p l)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (h2 : v l ≤ v j) (h1 : v j ≤ v i) (h3 : v l < v i) (hs : v i-v l ≤ 0.0003) :
    0 < divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v l) :=
  sharp9_small (sharp9_monotone sharp10_explicit_test (by norm_num)
    (sub_le_sub_right hα 1)) (by norm_num)
    (by linarith only [triad_interval.1,hα]) hp hn hi hj hl hij hil hjl h1 h2 h3 hs

theorem sharp10_center (h : ∀ t ∈ Ioo (-2.35:ℝ) (32/15), 0.0003 < |t| → 0 ≤ sharp10F t) :
    Sharp9Center := by
  intro t ht
  rcases le_or_gt |t| 0.0003 with hs|hs
  · exact sharp10F_local hs
  exact h t ht hs

end Selection
