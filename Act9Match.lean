import Act9Pair
import Act9Diff
import Act9Tilt

noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace Selection

variable {μ : Measure ℝ} {x t s K : ℝ} {H : ℝ → ℝ}

theorem act9_exponential (x t : ℝ) (hs : 0 ≤ s) :
    Pg9 (fun u => var9Weight (var9H x t u) s) := by
  simp only [var9Weight,if_neg (not_lt_of_ge hs)]
  apply (Pg9.cn 1).mono
  · exact Real.continuous_exp.comp (continuous_const.mul (var9_major x t).1.neg)
  intro u
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs (neg_nonpos.mpr (le_max_right _ _)))

theorem act9_raw_eq (hi : Act9Finite μ) (hs : 0 ≤ s) (K : ℝ)
    (hh : Pg9 (fun u => H (osc9Z x u))) {g : ℝ → ℝ} (hg : Pg9 g) (t : ℝ) :
    ∫ u, g u * act9W x t s K H (osc9Z x u) ∂μ =
      var9Raw μ (var9H x t) g s +
        s*K*var9Raw μ (var9H x t) (fun u => g u*H (osc9Z x u)) s := by
  let w := fun u => var9Weight (var9H x t u) s
  have hw : Pg9 w := act9_exponential x t hs
  have he (u : ℝ) : g u * act9W x t s K H (osc9Z x u) =
      g u*w u+s*K*(g u*H (osc9Z x u)*w u) := by
    unfold w act9W var9Weight var9H
    rw [if_neg (not_lt_of_ge hs),show s * -max (osc9Z x t-osc9Z x u) 0 =
      max (osc9Z x t-osc9Z x u) 0 * -s by ring]
    ring
  simp only [he]
  rw [integral_add (hi (hg.mul hw)) ((hi ((hg.mul hh).mul hw)).const_mul _),integral_mul_left]
  rfl

theorem act9_match (hi : Act9Finite μ) (hs : 0 ≤ s) (K : ℝ)
    (hh : Pg9 (fun u => H (osc9Z x u))) {g : ℝ → ℝ} (hg : Pg9 g) (t : ℝ) :
    mix9Moment μ x (act9W x t s K H) g =
      act9Moment μ (var9H x t) (fun u => H (osc9Z x u)) K g s := by
  have h0 := act9_raw_eq hi hs K hh (Pg9.cn 1) t
  simp only [one_mul] at h0
  rw [mix9Moment,act9Moment,act9_raw_eq hi hs K hh hg t,h0]

end Selection
