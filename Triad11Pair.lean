import Triad11Mixed

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

def Triad11Pair (F : ℝ → ℝ) (B : ℝ) :=
  Triad11Laplace F ∧ Triad11Laplace (fun s => B-F s)

variable {F D E : ℝ → ℝ} {B a b c : ℝ}

theorem Triad11Laplace.nonnegative (h : Triad11Laplace F) (s : ℝ) : 0 ≤ F s := by
  obtain ⟨w,hw,he⟩ := h
  apply nonneg_of_mul_nonneg_right _ (exp_pos (3*s^2/2))
  rw [← (he s).2]
  exact integral_nonneg (fun x => mul_nonneg (exp_pos _).le (hw x))

theorem Triad11Pair.val (h : Triad11Pair F B) (s : ℝ) : F s ∈ Icc 0 B :=
  ⟨h.1.nonnegative s,sub_nonneg.mp (h.2.nonnegative s)⟩

theorem Triad11Pair.second (h : Triad11Pair F B)
    (hd : ∀ t, HasDerivAt F (D t) t) (he : ∀ t, HasDerivAt D (E t) t) (s : ℝ) :
    0 ≤ E s+6*s*D s+(3+9*s^2)*F s ∧
    E s+6*s*D s+(3+9*s^2)*F s ≤ (3+9*s^2)*B := by
  have hf (t : ℝ) : HasDerivAt (fun z => B-F z) (-D t) t := (hd t).const_sub B
  have hg (t : ℝ) : HasDerivAt (fun z => -D z) (-E t) t := (he t).neg
  have h1 := nonneg_of_mul_nonneg_right ((h.1.bounds hd he).1 s).2 (exp_pos _)
  have h2 := nonneg_of_mul_nonneg_right ((h.2.bounds hf hg).1 s).2 (exp_pos _)
  dsimp only at h2
  exact ⟨h1,by linarith only [h2]⟩

theorem triad11_observe_complement {f : ℝ → ℝ}
    (hi : ∀ (v : Triad11Vec) (s : ℝ), Integrable
      (fun x => f (supportMax triad11N v x-s)) (gaussianSpace 3)) (B : ℝ)
    (v : Triad11Vec) (s : ℝ) :
    Triad11Observe (fun x => B-f x) v s = B - Triad11Observe f v s := by
  unfold Triad11Observe
  rw [integral_sub (integrable_const _) (hi v s)]
  simp

theorem triad11_pairs (hz : a+b+c = 0) {f : ℝ → ℝ}
    (hf : ∀ t, f t ∈ Icc 0 B)
    (hi : ∀ (v : Triad11Vec) (s : ℝ), Integrable
      (fun x => f (supportMax triad11N v x-s)) (gaussianSpace 3)) :
    Triad11Pair (Triad11Observe f 0) B ∧
    Triad11Pair (triad11Residual a b c f) ((1-triad11Scale a b c)*B) := by
  let g := fun x => B-f x
  have hg (z) : 0 ≤ g z := sub_nonneg.mpr (hf z).2
  have hj (v : Triad11Vec) (s : ℝ) : Integrable
      (fun x => g (supportMax triad11N v x-s)) (gaussianSpace 3) :=
    (integrable_const B).sub' (hi v s)
  have h1 := triad11_reference (fun t => (hf t).1) (hi 0)
  have h2 := triad11_laplace hz (fun t => (hf t).1) hi
  refine ⟨⟨h1,?_⟩,h2,?_⟩
  · rw [← show Triad11Observe g 0 = fun s => B-Triad11Observe f 0 s from
      funext (triad11_observe_complement hi B 0)]
    exact triad11_reference hg (hj 0)
  have hh : triad11Residual a b c g = fun s =>
      (1-triad11Scale a b c)*B-triad11Residual a b c f s := by
    funext s
    simp only [triad11Residual,triad11Avg,g,triad11_observe_complement hi B]
    ring
  exact hh ▸ triad11_laplace hz hg hj

end Selection
