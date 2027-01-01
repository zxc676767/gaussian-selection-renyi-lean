import Tail18Final

/-! An elementary common small-order window. The initial entropy
exception and the tail mass both shrink inside the requested tolerances. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {b u : ℝ}

theorem quota18_decay (hb : 0 < b) : tail18Radius b ≤ (50*b)^2 := by
  have hp : 0 < 50*b := by positivity
  have he : (50*b)⁻¹ ≤ exp ((50*b)⁻¹) :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have hf : exp (-(50*b)⁻¹) ≤ 50*b := by
    rw [exp_neg]
    exact (inv_le_comm₀ (exp_pos _) hp).mpr he
  rw [tail18Radius, show -(1/(25*b)) = -(50*b)⁻¹ + -(50*b)⁻¹ by
    field_simp
    ring,exp_add,sq]
  exact mul_self_le_mul_self (exp_pos _).le hf

theorem quota18_small (hn : 1 < n) {d h : ℝ} (hd : 0 < d) (hh : 0 < h) :
    ∃ b : ℝ, 0 < b ∧ b*(1+log n) ≤ 1/400 ∧ tail18Gap n b ≤ h ∧
      tail18Radius b ≤ d := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn.le
  have hp := log_nonneg hn'
  have hc : 0 < 1+log n := by positivity
  let b := min (h/10000) (min d ((1/400)/(1+log n)))
  have hb : 0 < b := by unfold b; positivity
  have hi : b ≤ h/10000 := min_le_left _ _
  have hs : b ≤ d ∧ b ≤ (1/400)/(1+log n) := le_min_iff.mp (min_le_right _ _)
  have hk : b*(1+log n) ≤ 1/400 := (le_div_iff₀ hc).mp hs.2
  have hu : b ≤ 1/400 := by nlinarith only [hk,mul_nonneg hb.le hp]
  refine ⟨b,hb,hk,?_,?_⟩
  · have hv := (quota18_decay hb)
    rw [tail18Gap,div_le_iff₀ (by positivity)]
    calc
      _ ≤ h*b := by nlinarith only [hv,mul_le_mul_of_nonneg_right hi hb.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hb.le hn') hh.le
  · exact (by linarith only [(tail18_radius hb hu).2,hb] : tail18Radius b ≤ b).trans hs.1

end Selection
