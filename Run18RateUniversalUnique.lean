import Run18RateUniversalBase

/-! For one fixed pair of adjacent supports, every coexistence entropy in any dimension coincides with the one in the smallest possible dimension. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem rateuniversal18_unique (r : ℕ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h : ℝ,
      (∃ n, rateuniversal18Tie n r u h) ↔ h = rateuniversal18H r u := by
  filter_upwards [self_mem_nhdsWithin,rateevent18_identify (r+2)] with u hu he
  intro h
  constructor
  · rintro ⟨n,ht⟩
    exact (he (rateuniversal18Index r) h).mp (rateuniversal18_reduce hu ht)
  rintro rfl
  have ht := (he (rateuniversal18Index r) (rateuniversal18H r u)).mpr rfl
  exact ⟨r+2,ht.1.1,ht.2⟩

theorem rateuniversal18_relative (r : ℕ) :
    Tendsto (fun u => (centerlaw18M u (rateuniversal18H r u) - rung18Next (r+1)) /
      (ratescale18R u * rung18Next (r+1))) (𝓝[>] 0) (𝓝 ratedil18K) :=
  rateevent18_relative (r+2) (rateuniversal18Index r)

end Selection
