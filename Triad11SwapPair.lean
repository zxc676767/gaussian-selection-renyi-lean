import Triad11Swap

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

variable {a b c u v w k B : ℝ}

theorem triad11_sym_swap (a b c : ℝ) :
    triad11Sym a b c = triad11Sym b a c := by
  have h : gaussianK (nearUniform 3) ![a,b,c] = gaussianK (nearUniform 3) ![b,a,c] := by
    funext t
    rw [triad11_product,triad11_product]
    ring
  unfold triad11Sym gaussianJ
  rw [h]

theorem Triad11Swap.pair (h : Triad11Swap a b c u v w k) {f : ℝ → ℝ}
    (hf : ∀ t, f t ∈ Icc 0 B)
    (hi : ∀ (p : Triad11Vec) (s : ℝ), Integrable
      (fun x => f (supportMax triad11N p x-s)) (gaussianSpace 3))
    (T : (ℝ → ℝ) → ℝ → ℝ)
    (he : ∀ (p : Triad11Vec) (s : ℝ), Triad11Observe f p s = T (gaussianJ (nearUniform 3) p) s) :
    Triad11Pair (fun s => T (triad11Sym a b c) s - k*T (triad11Sym u v c) s)
      ((1-k)*B) := by
  let g := fun x => B-f x
  have hg (z) : 0 ≤ g z := sub_nonneg.mpr (hf z).2
  have hj (p : Triad11Vec) (s : ℝ) : Integrable
      (fun x => g (supportMax triad11N p x-s)) (gaussianSpace 3) :=
    (integrable_const B).sub' (hi p s)
  have h1 := h.laplace (fun t => (hf t).1) hi
  have h2 := h.laplace hg hj
  have h3 : triad11SwapResidual a b c u v w k g = fun s =>
      (1-k)*B-triad11SwapResidual a b c u v w k f s := by
    funext s
    simp only [triad11SwapResidual,g,triad11_observe_complement hi B]
    ring
  have h4 : triad11SwapResidual a b c u v w k f =
      fun s => T (triad11Sym a b c) s - k*T (triad11Sym u v c) s := by
    funext s
    dsimp only [triad11SwapResidual]
    rw [he,he,he]
    change w*T (triad11Sym a b c) s + (1-w)*T (triad11Sym b a c) s -
      k*T (triad11Sym u v c) s = _
    rw [← triad11_sym_swap a b c]
    ring
  rw [h4] at h1
  rw [h3,h4] at h2
  exact ⟨h1,h2⟩

theorem Triad11Swap.second (h : Triad11Swap a b c u v w k) :
    Triad11Pair (fun s => deriv (deriv (triad11Sym a b c)) s -
      k*deriv (deriv (triad11Sym u v c)) s) ((1-k)*1) := by
  have hh (v : Triad11Vec) (s) := mixtureLoss_second (supportMax_meas triad11N v)
    (supportMax_integrable triad11N v) (maxLoss_integrable triad11N v) gaussianOmega_affine_bound s
  refine h.pair (f := fun x => -deriv gaussianOmega x)
    (fun t => ⟨neg_nonneg.mpr (gaussianOmega_deriv_range t).2.le,
      by change -deriv gaussianOmega t ≤ 1;linarith only [(gaussianOmega_deriv_range t).1]⟩)
    (fun v s => (hh v s).1) (fun J => deriv (deriv J)) ?_
  intro v s
  rw [gaussianJ_loss triad11N]
  exact (hh v s).2.deriv.symm

theorem Triad11Swap.third (h : Triad11Swap a b c u v w k) :
    Triad11Pair (fun s => triad11J3 (triad11Sym a b c) s -
      k*triad11J3 (triad11Sym u v c) s) ((1-k)*(1/3)) := by
  have hh (v : Triad11Vec) (s) := mixtureLoss_third (supportMax_meas triad11N v)
    (supportMax_integrable triad11N v) (maxLoss_integrable triad11N v) gaussianOmega_affine_bound s
  refine h.pair (f := deriv (deriv gaussianOmega))
    (fun t => ⟨(gaussianOmega_second_pos _).le,(gaussianOmega_second_lt_third _).le⟩)
    (fun v s => (hh v s).1) triad11J3 ?_
  intro v s
  rw [gaussianJ_loss triad11N]
  exact (hh v s).2.deriv.symm

end Selection
