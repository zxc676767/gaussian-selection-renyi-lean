import Run18TraceLawBase

/-! Normalized width and exact entropy charge per follower. Their centered difference uses the same entropy term in every support dimension. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def tailcurve18K (u : ℝ) := (√(centerlaw18K u))^3

def tailcurve18D (u : ℝ) := tailcurve18K u * centererr18R u

def tailcurve18A (n : ℕ) (u y : ℝ) :=
  tailcurve18K u * (gaussianWidth (tailcurve18P n u y)/centerlaw18R u/(n:ℝ))

def tailcurve18C (n : ℕ) (u y : ℝ) :=
  (1-(1-(n:ℝ)*(centerlaw18R u*y))^(1+u) - (n:ℝ)*(centerlaw18R u*y)^(1+u)) /
    (centerlaw18R u*(n:ℝ)*(1+u))

def tailcurve18V (n : ℕ) (u y : ℝ) :=
  tailcurve18A n u y - tailcurve18D u * tailcurve18C n u y

def tailcurve18U (n : ℕ) (u y : ℝ) :=
  tailcurve18K u * (quant18W (centerlaw18R u*y)/centerlaw18R u) -
    tailcurve18D u * tailcurve18C n u y

theorem tailcurve18_power (n : ℕ) (u y : ℝ) :
    (∑ i, tailcurve18P n u y i ^ (1+u)) =
      (1-(n:ℝ)*(centerlaw18R u*y))^(1+u) + (n:ℝ)*(centerlaw18R u*y)^(1+u) := by
  rw [Fin.sum_univ_succ,tailcurve18_zero]
  simp only [tailcurve18_succ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem tailcurve18_charge (hu : 0 < u) (hy : y ∈ tailcurve18Range n u)
    (hh : entropy (1+u) (tailcurve18P n u y) = h) :
    tailcurve18C n u y = tailcharge18B u h / (1+u) / (n:ℝ) := by
  have he := tailmass18_power (tailcurve18_law hy) hu hh
  rw [tailcurve18_power] at he
  rw [tailcurve18C,tailcharge18B,← he]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end Selection
