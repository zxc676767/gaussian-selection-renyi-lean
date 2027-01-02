import Run18OrderMaxResult

/-! A lower-order fiber with only complete equal-tail maximizers propagates along each such law to every higher order. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ordflat18_propagate [NeZero n] (ha : 1 < a) (hu : a < u)
    (hp : Law p) (ht : TwoPattern p 1 n)
    (hf : ∀ q : Fin (n+1) → ℝ, Orbit11Opt true a (entropy a p) q → TwoPattern q 1 n) :
    ∀ q : Fin (n+1) → ℝ, Orbit11Opt true u (entropy u p) q → TwoPattern q 1 n := by
  obtain ⟨r,hr⟩ := orbit12_achieved true ha
    (show entropy a p ∈ Icc 0 (log ↑(n+1 : ℕ)) from ⟨entropy_nonneg hp ha,entropy_le_log hp ha⟩)
  obtain ⟨σ,he⟩ := tailflat18_orbit ha (NeZero.pos n) hp rfl ht hr.1 hr.2.1 (hf r hr)
  have ho := ordmax18_perm hr σ
  rw [← he] at ho
  exact fun _ hq => ordmax18_transport ha hu ht ho hq

end Selection
