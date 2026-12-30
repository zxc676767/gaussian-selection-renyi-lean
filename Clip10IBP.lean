import Clip10Base

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem clip10_ibp {a : ℝ} {f g : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t) (hi : Integrable f) (hg : Integrable g) :
    (∫ t in Ioi a, g t) = -f a := by
  have h := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := a)
    (fun t _ => hd t) hg.integrableOn hi.integrableOn
  exact (integral_Ioi_of_hasDerivAt_of_tendsto' (a := a) (fun t _ => hd t)
    hg.integrableOn h).trans (zero_sub _)

theorem clip10_raw_one (a : ℝ) : clip10Raw a 1 = clip10U a := by
  let f := gaussianPDFReal 0 1
  let g := fun t => gaussianPDFReal 0 1 t * (t-a)^1
  have hd (t : ℝ) : HasDerivAt f (-(g t + a*f t)) t := by
    convert standardPDF_deriv t using 1
    unfold f g
    ring
  have hf := integrable_gaussianPDFReal 0 1
  have hg := clip10_raw_int a 1
  have he := clip10_ibp (a := a) hd hf (hg.add (hf.const_mul a)).neg
  have h0 : (∫ t in Ioi a, f t) = gaussianPhi (-a) := by
    simpa [clip10Raw] using clip10_raw_zero a
  rw [integral_neg,integral_add hg.integrableOn ((hf.const_mul a).integrableOn),
    integral_mul_left,h0,neg_inj] at he
  exact eq_sub_of_add_eq he

theorem clip10_rec (a : ℝ) (n : ℕ) :
    clip10Raw a (n+2) = ((n+1:ℕ) : ℝ)*clip10Raw a n-a*clip10Raw a (n+1) := by
  let f := fun (i : ℕ) (t : ℝ) => gaussianPDFReal 0 1 t*(t-a)^i
  have hd (t : ℝ) : HasDerivAt (f (n+1))
      (((n+1:ℕ) : ℝ)*f n t - a*f (n+1) t - f (n+2) t) t := by
    convert (standardPDF_deriv t).mul (((hasDerivAt_id' t).sub_const a).pow (n+1)) using 1
    unfold f
    simp only [Nat.add_sub_cancel, mul_one, pow_succ]
    ring
  have hi : ∀ i, Integrable (f i) := clip10_raw_int a
  have ha := (hi n).const_mul ((n+1:ℕ) : ℝ)
  have hb := (hi (n+1)).const_mul a
  have he := clip10_ibp (a := a) hd (hi _) ((ha.sub hb).sub (hi _))
  rw [integral_sub (ha.sub' hb).integrableOn (hi (n+2)).integrableOn,
    integral_sub ha.integrableOn hb.integrableOn,integral_mul_left,integral_mul_left,
    show f (n+1) a = 0 by simp [f],neg_zero,sub_eq_zero] at he
  exact he.symm

theorem clip10_raw_two (a : ℝ) : clip10Raw a 2 = clip10V a := by
  simpa [clip10V,clip10_raw_one,clip10_raw_zero] using clip10_rec a 0

theorem clip10_raw_three (a : ℝ) : clip10Raw a 3 = clip10T a := by
  simpa [clip10T,clip10_raw_two,clip10_raw_one] using clip10_rec a 1

end Selection
