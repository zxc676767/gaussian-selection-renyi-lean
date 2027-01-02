import Run18QuotaChord
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Trace entropies. The second derivative is only needed on the open
unit interval. Neither derivative is extended continuously to the endpoints. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


structure Trace18 (ψ : ℝ → ℝ) : Prop where
  zero : ψ 0 = 0
  one : ψ 1 = 0
  cont : ContinuousOn ψ (Icc 0 1)
  first : ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ ψ x
  second : ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ (deriv ψ) x
  neg : ∀ x ∈ Ioo (0:ℝ) 1, deriv (deriv ψ) x < 0
  order : AntitoneOn (fun x => -x * deriv (deriv ψ) x) (Ioo 0 1)

def trace18S (ψ : ℝ → ℝ) {n : ℕ} (p : Fin n → ℝ) := ∑ i, ψ (p i)

def trace18B (ψ : ℝ → ℝ) (u : ℝ) := ψ u + ψ (1-u)

variable {ψ : ℝ → ℝ}

theorem trace18_concave (hs : Trace18 ψ) : StrictConcaveOn ℝ (Icc 0 1) ψ :=
  strictConcaveOn_of_deriv2_neg (convex_Icc _ _) hs.cont
    (by rw [interior_Icc]; exact hs.neg)

theorem trace18_increasing (hs : Trace18 ψ) : StrictMonoOn (trace18B ψ) (Icc 0 (1/2)) := by
  intro x hx y hy h
  have ht : y ∈ Ioo x (1-x) := ⟨h, by linarith only [hy.2,h]⟩
  have hu : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,by linarith only [hx.2]⟩
  have hv : 1-x ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩
  have h' := quota18_strict (trace18_concave hs).neg hu hv ht
  simp only [Pi.neg_apply] at h'
  unfold trace18B
  linarith only [h']

end Selection
