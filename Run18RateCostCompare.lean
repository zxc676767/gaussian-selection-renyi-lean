import Run18RateCostBase

/-! An exact weighted comparison on every positive subinterval. The extra linear term keeps the denominator nonzero at one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def ratecost18H (x : ℝ) := shiftpair18F x + x

theorem ratecost18_h_cont : Continuous ratecost18H :=
  shiftpair18_continuous.add continuous_id

theorem ratecost18_h_d (hy : 0 < y) :
    HasDerivAt ratecost18H ((log y)^2+1) y :=
  (shiftpair18_deriv hy).add (hasDerivAt_id' y)

theorem ratecost18_compare (hu : 0 < u) (hx : 0 < x) (hy : x < y)
    (hr : centerlaw18R u*y < 1) :
    ∃ t ∈ Ioo x y, ratecost18E u y - ratecost18E u x =
      (ratecost18H y - ratecost18H x) *
        (ratecost18D u (-log t) / ((-log t)^2+1)) := by
  obtain ⟨t,ht,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (ratecost18E u) (fun z => ratecost18D u (-log z)) hy
    ((ratecost18_error_cont hu hr).mono (Icc_subset_Icc hx.le le_rfl))
    (fun z hz => ratecost18_error_d hu (hx.trans hz.1) (tailcost18_mem hr hz.2.le))
    ratecost18H (fun z => (log z)^2+1) ratecost18_h_cont.continuousOn
    (fun z hz => ratecost18_h_d (hx.trans hz.1))
  refine ⟨t,ht,?_⟩
  rw [neg_sq,← mul_div_assoc]
  apply (eq_div_iff (by positivity : (log t)^2+1 ≠ 0)).mpr
  linarith only [he]

end Selection
