import Triad11Jensen
import Triad11Pair

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

variable {a b c B : ℝ}

theorem triad11_cyclic_pair (hz : a+b+c = 0) {f : ℝ → ℝ}
    (hf : ∀ t, f t ∈ Icc 0 B)
    (hi : ∀ (v : Triad11Vec) (s : ℝ), Integrable
      (fun x => f (supportMax triad11N v x-s)) (gaussianSpace 3))
    (T : (ℝ → ℝ) → ℝ → ℝ)
    (he : ∀ (v : Triad11Vec) (s : ℝ), Triad11Observe f v s = T (gaussianJ (nearUniform 3) v) s) :
    Triad11Pair (T sharp9P) B ∧
      Triad11Pair (fun s => T (triad11Sym a b c) s - triad11Scale a b c*T sharp9P s)
        ((1-triad11Scale a b c)*B) := by
  obtain ⟨h0,h1⟩ := triad11_pairs hz hf hi
  have he' : Triad11Observe f 0 = T sharp9P := funext (he 0)
  have hf' : triad11Residual a b c f =
      fun s => T (triad11Sym a b c) s - triad11Scale a b c*T sharp9P s := by
    funext s
    dsimp only [triad11Residual,triad11Avg]
    rw [he,he,he,he]
    change (T (triad11Sym a b c) s + T (triad11Sym b c a) s + T (triad11Sym c a b) s)/3 -
      triad11Scale a b c*T sharp9P s = _
    rw [← triad11_sym_cyclic b c a,← triad11_sym_cyclic a b c]
    ring
  rw [he'] at h0
  rw [hf'] at h1
  exact ⟨h0,h1⟩

theorem triad11_second_pair (hz : a+b+c = 0) :
    Triad11Pair sharp10C 1 ∧
      Triad11Pair (fun s => deriv (deriv (triad11Sym a b c)) s - triad11Scale a b c*sharp10C s)
        ((1-triad11Scale a b c)*1) := by
  have hh (v : Triad11Vec) (s) := mixtureLoss_second (supportMax_meas triad11N v)
    (supportMax_integrable triad11N v) (maxLoss_integrable triad11N v) gaussianOmega_affine_bound s
  refine triad11_cyclic_pair hz (f := fun x => -deriv gaussianOmega x)
    (fun t => ⟨neg_nonneg.mpr (gaussianOmega_deriv_range t).2.le,
      by change -deriv gaussianOmega t ≤ 1;linarith only [(gaussianOmega_deriv_range t).1]⟩)
    (fun v s => (hh v s).1) (fun J => deriv (deriv J)) ?_
  intro v s
  rw [gaussianJ_loss triad11N]
  exact (hh v s).2.deriv.symm

theorem triad11_third_pair (hz : a+b+c = 0) :
    Triad11Pair sharp10D (1/3) ∧
      Triad11Pair (fun s => triad11J3 (triad11Sym a b c) s - triad11Scale a b c*sharp10D s)
        ((1-triad11Scale a b c)*(1/3)) := by
  have hh (v : Triad11Vec) (s) := mixtureLoss_third (supportMax_meas triad11N v)
    (supportMax_integrable triad11N v) (maxLoss_integrable triad11N v) gaussianOmega_affine_bound s
  refine triad11_cyclic_pair hz (f := deriv (deriv gaussianOmega))
    (fun t => ⟨(gaussianOmega_second_pos _).le,(gaussianOmega_second_lt_third _).le⟩)
    (fun v s => (hh v s).1) triad11J3 ?_
  intro v s
  rw [gaussianJ_loss triad11N]
  exact (hh v s).2.deriv.symm

end Selection
