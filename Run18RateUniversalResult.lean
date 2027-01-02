import Run18RateUniversalUnique
import Run18RateTransferUp

/-! One threshold, uniform in the ambient dimension for each fixed adjacent pair. The only obstruction to its survival in a larger dimension is a strict improvement of the minimum. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem rateuniversal18_result (r : ℕ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0,
      rateuniversal18Tie (r+2) r u (rateuniversal18H r u) ∧
      ∀ n : ℕ, r+2 ≤ n → ∀ h : ℝ,
        rateuniversal18Tie n r u h ↔ h = rateuniversal18H r u ∧
          orbit11Answer false (r+2+1) (1+u) h = orbit11Answer false (n+1) (1+u) h := by
  filter_upwards [self_mem_nhdsWithin,rateuniversal18_unique r] with u hu he
  obtain ⟨n,ht⟩ := (he (rateuniversal18H r u)).mpr rfl
  have hz := rateuniversal18_reduce hu ht
  refine ⟨⟨ht.1,hz.2⟩,?_⟩
  intro l hl h
  constructor
  · intro ha
    exact ⟨(he h).mp ⟨l,ha⟩,(ratetransfer18_down hu hl (by omega) ha.2.2).2⟩
  rintro ⟨rfl,hw⟩
  exact ⟨ht.1,ratetransfer18_up hu hl hw hz.2.1,ratetransfer18_up hu hl hw hz.2.2⟩

end Selection
