import Run18WideExcludeFull
import Run18FloorRows
import Run18TailRegionUniform

/-! A uniform exponential upper bound on the number of positive followers over compact positive mass ranges, independent of the ambient dimension. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem wideexclude18_result {K : Set ℝ} (hK : IsCompact K) (hp : K ⊆ Ioi 0) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h ∈ K →
      ∀ (n : ℕ) (p : Fin (n+1) → ℝ), Orbit11Opt false (1+u) h p →
      (((positiveSupport p).card-1 : ℕ) : ℝ) < exp (49/100*centerlaw18K u) := by
  apply tailreg18_uniform hK centerlaw18M (fun u h =>
    ∀ (n : ℕ) (p : Fin (n+1) → ℝ), Orbit11Opt false (1+u) h p →
      (((positiveSupport p).card-1 : ℕ) : ℝ) < exp (49/100*centerlaw18K u))
  intro G f m hm hG hf
  have hb : Tendsto (fun u : ℝ => u) G (𝓝[>] 0) := tendsto_id.mono_left hG
  filter_upwards [wideexclude18_full (hp hm) hb hf,
    (tendsto_nhdsWithin_iff.mp hb).2] with u hi hu
  intro n p ho
  let l := (positiveSupport p).card-1
  change (l:ℝ) < _
  rcases Nat.eq_zero_or_pos l with hl|hl
  · rw [hl, Nat.cast_zero]
    exact exp_pos _
  have he : (positiveSupport p).card = l+1 := by dsimp [l] at *; omega
  obtain ⟨q,_,hq,hq'⟩ := floor18_delete (lt_add_of_pos_right _ (show 0 < u from hu)) ho he
  exact hi l q hl hq hq'

end Selection
