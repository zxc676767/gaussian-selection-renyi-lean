import Run18TraceChartExact
import Run18TraceChargeOrder

/-! Increasing entropy gives a strictly increasing recovered coordinate, even without assuming a positive centering denominator. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trchart18_increasing (n : ℕ) [NeZero n] (hu : 0 < u) :
    StrictMonoOn (trchart18Y n u) (Ioo 0 (log 2)) := by
  intro x hx y hy hxy
  obtain ⟨hs,he⟩ := trchart18_exact n hu hx
  obtain ⟨ht,hg⟩ := trchart18_exact n hu hy
  apply ((tracech18_increasing hu).lt_iff_lt hs ht).mp
  rw [tailcurve18_charge hu hs he,tailcurve18_charge hu ht hg,tailcharge18B,tailcharge18B]
  have hl := exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left hxy hu))
  exact div_lt_div_of_pos_right (div_lt_div_of_pos_right
    (div_lt_div_of_pos_right (sub_lt_sub_left hl 1) (centerlaw18_radius _))
      (by positivity)) (Nat.cast_pos.mpr (NeZero.pos n))

end Selection
