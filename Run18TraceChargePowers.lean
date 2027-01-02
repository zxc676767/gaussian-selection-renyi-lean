import Run18TraceLawShape

/-! Derivatives of the leader and follower power terms, on the interior of the physical mass interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def tracech18L (n : ℕ) (u y : ℝ) := 1-(n:ℝ)*(centerlaw18R u*y)

theorem tracech18_pos (hy : y ∈ tailcurve18Range n u) : 0 < tracech18L n u y := by
  unfold tracech18L
  linarith only [hy.2]

theorem tracech18_small (hy : y ∈ tailcurve18Range n u) : tracech18L n u y ≤ 1 :=
  sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (mul_pos (centerlaw18_radius u) hy.1).le)

theorem tracech18_top (hy : y ∈ tailcurve18Range n u) (a : ℝ) :
    HasDerivAt (fun t => (tracech18L n u t)^a)
      (-(a*(tracech18L n u y)^(a-1)*((n:ℝ)*centerlaw18R u))) y := by
  have ht : HasDerivAt (tracech18L n u) (-((n:ℝ)*centerlaw18R u)) y := by
    have h := (((hasDerivAt_id' y).const_mul (centerlaw18R u)).const_mul (n:ℝ)).const_sub 1
    simpa only [mul_one] using h
  convert ht.rpow_const (p:=a) (Or.inl (tracech18_pos hy).ne') using 1
  ring

theorem tracech18_bottom (hy : 0 < y) (u a : ℝ) :
    HasDerivAt (fun t => (centerlaw18R u*t)^a)
      (a*(centerlaw18R u*y)^(a-1)*centerlaw18R u) y := by
  have ht : HasDerivAt (fun t => centerlaw18R u*t) (centerlaw18R u) y := by
    simpa only [mul_one] using (hasDerivAt_id' y).const_mul (centerlaw18R u)
  convert ht.rpow_const (p:=a) (Or.inl (mul_pos (centerlaw18_radius u) hy).ne') using 1
  ring

end Selection
