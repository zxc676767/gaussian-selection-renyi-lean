import Triad11Convex
import Triad11Laplace

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

variable {F D E : ℝ → ℝ} {a b x s : ℝ}

theorem Triad11Mix.second (h : Triad11Mix F) (hD : ∀ t, HasDerivAt F (D t) t)
    (hE : ∀ t, HasDerivAt D (E t) t) (s : ℝ) : 0 ≤ E s :=
  fisher_second (h.convex.subset (subset_univ _) (convex_Ici _)) hD (hE s)

theorem Triad11Mix.second_convex (h : Triad11Mix F) (hD : ∀ t, HasDerivAt F (D t) t)
    (hE : ∀ t, HasDerivAt D (E t) t) : ConvexOn ℝ univ E := by
  refine ⟨convex_univ,?_⟩
  intro u _ v _ a b ha hb hz
  simp only [smul_eq_mul]
  let G := fun t => a*F (u+t)+b*F (v+t)-F ((a*u+b*v)+t)
  let H := fun t => a*D (u+t)+b*D (v+t)-D ((a*u+b*v)+t)
  let K := fun t => a*E (u+t)+b*E (v+t)-E ((a*u+b*v)+t)
  have h1 (w t : ℝ) : HasDerivAt (fun z => F (w+z)) (D (w+t)) t := by
    simpa only [Function.comp_def,mul_one] using
      (hD (w+t)).comp t ((hasDerivAt_id' t).const_add w)
  have h2 (w t : ℝ) : HasDerivAt (fun z => D (w+z)) (E (w+t)) t := by
    simpa only [Function.comp_def,mul_one] using
      (hE (w+t)).comp t ((hasDerivAt_id' t).const_add w)
  have h3 (t) : HasDerivAt G (H t) t :=
    (((h1 u t).const_mul a).add ((h1 v t).const_mul b)).sub (h1 _ t)
  have h4 (t) : HasDerivAt H (K t) t :=
    (((h2 u t).const_mul a).add ((h2 v t).const_mul b)).sub (h2 _ t)
  simpa only [K,add_zero,sub_nonneg] using (h.gap ha hb hz u v).second h3 h4 0

def triad11Weighted (F : ℝ → ℝ) (s : ℝ) := exp (3*s^2/2)*F s
def triad11Linear (F D : ℝ → ℝ) (s : ℝ) := exp (3*s^2/2)*(D s+3*s*F s)
def triad11Quadratic (F D E : ℝ → ℝ) (s : ℝ) :=
  exp (3*s^2/2)*(E s+6*s*D s+(3+9*s^2)*F s)

theorem triad11_bell_deriv (s : ℝ) :
    HasDerivAt (fun t => exp (3*t^2/2)) (exp (3*s^2/2)*(3*s)) s := by
  convert ((((hasDerivAt_id' s).pow 2).const_mul 3).div_const 2).exp using 1
  push_cast
  ring

theorem triad11_weighted_first (hD : ∀ t, HasDerivAt F (D t) t) (s : ℝ) :
    HasDerivAt (triad11Weighted F) (triad11Linear F D s) s := by
  convert (triad11_bell_deriv s).mul (hD s) using 1
  unfold triad11Linear
  ring

theorem triad11_weighted_second (hD : ∀ t, HasDerivAt F (D t) t)
    (hE : ∀ t, HasDerivAt D (E t) t) (s : ℝ) :
    HasDerivAt (triad11Linear F D) (triad11Quadratic F D E s) s := by
  convert (triad11_bell_deriv s).mul ((hE s).add
    (((hasDerivAt_id' s).const_mul 3).mul (hD s))) using 1
  unfold triad11Quadratic
  ring

theorem Triad11Laplace.bounds (h : Triad11Laplace F)
    (hD : ∀ t, HasDerivAt F (D t) t) (hE : ∀ t, HasDerivAt D (E t) t) :
    (∀ s, 0 ≤ F s ∧ 0 ≤ triad11Quadratic F D E s) ∧
      ConvexOn ℝ univ (triad11Quadratic F D E) := by
  have hm : Triad11Mix (triad11Weighted F) := h
  refine ⟨fun s => ⟨?_,hm.second (triad11_weighted_first hD)
    (triad11_weighted_second hD hE) s⟩,
    hm.second_convex (triad11_weighted_first hD) (triad11_weighted_second hD hE)⟩
  obtain ⟨w,hw,he⟩ := h
  apply nonneg_of_mul_nonneg_right _ (exp_pos (3*s^2/2))
  rw [← (he s).2]
  exact integral_nonneg (fun x => mul_nonneg (exp_pos _).le (hw x))

end Selection
