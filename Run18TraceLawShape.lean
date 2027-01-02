import Run18TraceLawBase
import TwoLevelFinite

/-! On the open range the first coordinate is the unique leader and every follower has positive mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tailcurve18_strict [NeZero n] (hy : y ∈ tailcurve18Range n u) :
    centerlaw18R u*y < 1-(n:ℝ)*(centerlaw18R u*y) := by
  have ht : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have he := mul_le_mul_of_nonneg_right ht (mul_pos (centerlaw18_radius u) hy.1).le
  linarith only [hy.2,he]

theorem tailcurve18_leader [NeZero n] (hy : y ∈ tailcurve18Range n u) :
    ∀ i, tailcurve18P n u y i ≤ tailcurve18P n u y 0 := by
  intro i
  cases i using Fin.cases with
  | zero => exact le_rfl
  | succ i => rw [tailcurve18_succ,tailcurve18_zero]; exact (tailcurve18_strict hy).le

theorem tailcurve18_pattern [NeZero n] (hy : y ∈ tailcurve18Range n u) :
    TwoPattern (tailcurve18P n u y) 1 n := by
  have hx := tailcurve18_strict hy
  have h1 : massClass (tailcurve18P n u y) (1-(n:ℝ)*(centerlaw18R u*y)) = {0} := by
    ext i
    cases i using Fin.cases with
    | zero => simp [mem_massClass,tailcurve18_zero]
    | succ i => simp [mem_massClass,tailcurve18_succ,hx.ne,Fin.succ_ne_zero]
  have h2 : massClass (tailcurve18P n u y) (centerlaw18R u*y) = Finset.univ.erase 0 := by
    ext i
    cases i using Fin.cases with
    | zero => simp [mem_massClass,tailcurve18_zero,hx.ne']
    | succ i => simp [mem_massClass,tailcurve18_succ,Fin.succ_ne_zero]
  refine ⟨_,_,mul_pos (centerlaw18_radius u) hy.1,hx,by rw [h1,Finset.card_singleton],
    by simp [h2],?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact Or.inl (tailcurve18_zero n u y)
  | succ i => exact Or.inr (Or.inl (tailcurve18_succ u y i))

end Selection
