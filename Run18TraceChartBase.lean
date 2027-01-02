import Run18RecoverTailChart
import Run18TraceLawBase

/-! Recover a common follower mass from entropy using the uniform conditional distribution. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def trchart18Q (n : ℕ) : Fin n → ℝ := fun _ => (n:ℝ)⁻¹

def trchart18X (n : ℕ) (u h : ℝ) := recovertail18X (1+u) h (trchart18Q n)

def trchart18Y (n : ℕ) (u h : ℝ) :=
  trchart18X n u h / centerlaw18R u / (n:ℝ)

theorem trchart18_law (n : ℕ) [NeZero n] : Law (trchart18Q n) := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _),?_⟩
  simp only [trchart18Q,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_inv_cancel₀ hn]

theorem trchart18_unit (n : ℕ) (u h : ℝ) :
    centerlaw18R u * trchart18Y n u h = trchart18X n u h / (n:ℝ) := by
  rw [trchart18Y,←mul_div_assoc,mul_div_cancel₀ _ (centerlaw18_radius _).ne']

theorem trchart18_sum (n : ℕ) [NeZero n] (u h : ℝ) :
    (n:ℝ) * (centerlaw18R u * trchart18Y n u h) = trchart18X n u h := by
  rw [trchart18_unit,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

end Selection
