import Run18CenterLawEntropy

/-! Exact logarithmic change of variables for the entropy threshold, with no information about the optimizing law used. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widelog18_identity (hu : 0 < u) (hh : 0 < h) (hd : 0 < centerlaw18D u)
    (hp : 0 < m) :
    log h - (log (m*centerlaw18L) - centerlaw18K u - log u) =
    (log (centerlaw18M u h)-log m) + (log (centerlaw18D u)-log centerlaw18L) +
      (log (u*h)-log (1-exp (-(u*h)))) := by
  have hr := centerlaw18_radius u
  have he := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hu hh)))
  rw [centerlaw18M,log_div he.ne' (mul_pos hd hr).ne',log_mul hd.ne' hr.ne',
    log_mul hu.ne' hh.ne',log_mul hp.ne' centerlaw18_pos.ne',centerlaw18R,log_exp]
  ring

end Selection
