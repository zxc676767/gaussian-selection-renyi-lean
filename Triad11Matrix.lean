import Triad11Central
import Mathlib.Algebra.QuadraticDiscriminant

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

variable {F D E : ℝ → ℝ} {B a b c : ℝ}

/-- An arbitrary exponential tilt preserves convexity of these mixtures.
The argument uses their integral representation only at three points. -/
theorem Triad11Mix.tilt (h : Triad11Mix F) (u : ℝ) :
    ConvexOn ℝ univ (fun t => exp (u*t)*F t) := by
  obtain ⟨w,hw,h⟩ := h
  let G := fun s x => exp ((u-triad11Sum x)*s)*w x
  have he (s) : Integrable (G s) ∧ (∫ x, G s x) = exp (u*s)*F s := by
    have hg : G s = fun x => exp (u*s)*(exp (-triad11Sum x*s)*w x) := by
      funext x
      dsimp only [G]
      rw [← mul_assoc,← exp_add,show (u-triad11Sum x)*s = u*s+ -triad11Sum x*s by ring]
    rw [hg,integral_mul_left,(h s).2]
    exact ⟨(h s).1.const_mul _,rfl⟩
  refine ⟨convex_univ,?_⟩
  intro s _ t _ a b ha hb hz
  simp only [smul_eq_mul]
  rw [← (he (a*s+b*t)).2,← (he s).2,← (he t).2,← integral_mul_left,← integral_mul_left,
    ← integral_add ((he s).1.const_mul a) ((he t).1.const_mul b)]
  apply integral_mono (he _).1 (((he s).1.const_mul a).add'' ((he t).1.const_mul b))
  intro x
  dsimp only [G]
  linarith only [mul_le_mul_of_nonneg_right (triad11_exp_convex ha hb hz s t
    (u-triad11Sum x)) (hw x)]

theorem Triad11Mix.quadratic (h : Triad11Mix F)
    (hd : ∀ t, HasDerivAt F (D t) t) (he : ∀ t, HasDerivAt D (E t) t)
    (s u : ℝ) : 0 ≤ E s+2*u*D s+u^2*F s := by
  let g := fun t => exp (u*t)
  have hg (t) : HasDerivAt g (g t*u) t := by
    simpa only [g,mul_one] using (((hasDerivAt_id' t).const_mul u).exp)
  let H := fun t => g t*u*F t+g t*D t
  have hh (t) : HasDerivAt (fun z => g z*F z) (H t) t := (hg t).mul (hd t)
  have hk : HasDerivAt H (g s*(E s+2*u*D s+u^2*F s)) s := by
    convert (((hg s).mul_const u).mul (hd s)).add ((hg s).mul (he s)) using 1
    ring
  exact nonneg_of_mul_nonneg_right
    (fisher_second ((h.tilt u).subset (subset_univ _) (convex_Ici _)) hh hk) (exp_pos _)

theorem Triad11Laplace.quadratic (h : Triad11Laplace F)
    (hd : ∀ t, HasDerivAt F (D t) t) (he : ∀ t, HasDerivAt D (E t) t)
    (s u : ℝ) : 0 ≤ F s*(u*u)+2*D s*u+(E s+3*F s) := by
  have hm : Triad11Mix (triad11Weighted F) := h
  have hq := hm.quadratic (triad11_weighted_first hd)
    (triad11_weighted_second hd he) s (u-3*s)
  unfold triad11Weighted triad11Linear triad11Quadratic at hq
  apply nonneg_of_mul_nonneg_right _ (exp_pos (3*s^2/2))
  linarith only [hq]

/-- Both matrices [[f,d],[d,e+3f]] and [[B-f,-d],[-d,3(B-f)-e]]
are positive semidefinite, at every shift. -/
def Triad11Matrix (B f d e : ℝ) : Prop :=
  f ∈ Icc 0 B ∧ e+3*f ∈ Icc 0 (3*B) ∧
  d^2 ≤ f*(e+3*f) ∧ d^2 ≤ (B-f)*(3*(B-f)-e)

theorem Triad11Pair.matrix (h : Triad11Pair F B)
    (hd : ∀ t, HasDerivAt F (D t) t) (he : ∀ t, HasDerivAt D (E t) t) (s : ℝ) :
    Triad11Matrix B (F s) (D s) (E s) := by
  have hf (t : ℝ) : HasDerivAt (fun z => B-F z) (-D t) t := (hd t).const_sub B
  have hg (t : ℝ) : HasDerivAt (fun z => -D z) (-E t) t := (he t).neg
  have hp := h.1.quadratic hd he s
  have hm := h.2.quadratic hf hg s
  have h1 := discrim_le_zero hp
  have h2 := discrim_le_zero hm
  unfold discrim at h1 h2
  exact ⟨h.val s,⟨by linarith only [hp 0],by linarith only [hm 0]⟩,
    by linarith only [h1],by linarith only [h2]⟩

theorem Triad11Matrix.bounds {f d e : ℝ} (h : Triad11Matrix B f d e) :
    d^2 ≤ 3*f*(B-f) ∧ 4*d^2 ≤ 3*B^2 ∧ |e| ≤ 3*B := by
  obtain ⟨⟨hf,hf'⟩,⟨he,he'⟩,h1,h2⟩ := h
  have hd : d^2 ≤ 3*f*(B-f) := by
    rcases lt_or_eq_of_le (hf.trans hf') with hp|hp
    · apply le_of_mul_le_mul_left _ hp
      linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hf'),
        mul_le_mul_of_nonneg_left h2 hf]
    have hz := le_antisymm (hf'.trans hp.ge) hf
    rw [hz] at h1 ⊢
    simpa using h1
  exact ⟨hd,by linarith only [hd,sq_nonneg (B-2*f)],
    abs_le.mpr ⟨by linarith only [he,hf'],by linarith only [he',hf]⟩⟩

set_option maxHeartbeats 600000 in
theorem triad11_centered_global (hz : a+b+c = 0) (s : ℝ) :
    let k := triad11Scale a b c
    let J := triad11Sym a b c
    let f := deriv (deriv J) s-k*sharp10C s
    let d := triad11J3 J s-k*sharp10D s
    let e := triad11J4 J s-k*sharp10E s
    let g := triad11J5 J s-k*deriv sharp10E s
    J s ∈ Icc (k*sharp9P s) (sharp9P s) ∧
    deriv J s ∈ Icc (k*sharp10B s) (sharp10B s) ∧
    Triad11Matrix (1-k) f d e ∧ Triad11Matrix ((1-k)/3) d e g ∧
    12*e^2 ≤ (1-k)^2 ∧ |g| ≤ 1-k := by
  intro k J f d e g
  have hD (t) : HasDerivAt (fun x => deriv (deriv J) x-k*sharp10C x)
      (triad11J3 J t-k*sharp10D t) t :=
    ((gaussianJ_thrice triad11N ![a,b,c] t).hasDerivAt).sub
      ((sharp10C_diff t).hasDerivAt.const_mul k)
  have hd (t) : HasDerivAt (fun x => triad11J3 J x-k*sharp10D x)
      (triad11J4 J t-k*sharp10E t) t :=
    ((triad11_fourth triad11N ![a,b,c] t).2.differentiableAt.hasDerivAt).sub
      ((triad11_Dderiv t).const_mul k)
  have he (t) : HasDerivAt (fun x => triad11J4 J x-k*sharp10E x)
      (triad11J5 J t-k*deriv sharp10E t) t :=
    ((triad11_fifth triad11N ![a,b,c] t).2.differentiableAt.hasDerivAt).sub
      ((triad11_Ederiv t).const_mul k)
  have h1 : Triad11Matrix ((1-k)*1) f d e := (triad11_second_pair hz).2.matrix hD hd s
  have h2 : Triad11Matrix ((1-k)*(1/3)) d e g := (triad11_third_pair hz).2.matrix hd he s
  rw [mul_one] at h1
  rw [show (1-k)*(1/3) = (1-k)/3 by ring] at h2
  obtain ⟨hm,hn⟩ := triad11_first_transfer hz s
  exact ⟨hm,hn,h1,h2,by linear_combination 3 * h2.bounds.2.1,by linarith only [h2.bounds.2.2]⟩

end Selection
