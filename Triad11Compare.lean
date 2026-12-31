import Triad11Jensen

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

variable {a b c : ℝ}

theorem triad11_transfer_positive (hz : a+b+c = 0) {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ f t)
    (h0 : Integrable (fun t => gaussianK (nearUniform 3) 0 t*f t))
    (hv : Integrable (fun t => gaussianK (nearUniform 3) ![a,b,c] t*f t)) :
    let I := ∫ t, gaussianK (nearUniform 3) 0 t*f t
    (∫ t, gaussianK (nearUniform 3) ![a,b,c] t*f t) ∈ Icc (triad11Scale a b c*I) I := by
  intro I
  constructor
  · unfold I
    rw [← integral_mul_left]
    apply integral_mono (h0.const_mul _) hv
    intro t
    dsimp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (triad11_jensen hz t).1 (hf t)
  exact integral_mono hv h0 fun t =>
    mul_le_mul_of_nonneg_right (triad11_jensen hz t).2 (hf t)

theorem triad11_first_transfer (hz : a+b+c = 0) (s : ℝ) :
    triad11Sym a b c s ∈ Icc (triad11Scale a b c*sharp9P s) (sharp9P s) ∧
    deriv (triad11Sym a b c) s ∈ Icc (triad11Scale a b c*sharp10B s) (sharp10B s) := by
  have hk (v : Triad11Vec) := momentZone_first (nearKernel triad11N v) s
  have hf (v : Triad11Vec) : deriv (gaussianJ (nearUniform 3) v) s =
      ∫ t, gaussianK (nearUniform 3) v t*(gaussianOmega (t-s)*millsL (t-s)) := (hk v).2.deriv
  constructor
  · exact triad11_transfer_positive hz (f := fun t => gaussianOmega (t-s))
      (fun _ => (gaussianOmega_pos _).le)
      (gaussianJ_kernel_integrable triad11N 0 s) (gaussianJ_kernel_integrable triad11N _ s)
  unfold triad11Sym sharp10B sharp9P
  rw [hf,hf]
  exact triad11_transfer_positive hz (f := fun t => gaussianOmega (t-s)*millsL (t-s))
    (fun _ => (mul_pos (gaussianOmega_pos _) (millsL_pos _)).le) (hk 0).1 (hk _).1

end Selection
