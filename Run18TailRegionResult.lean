import Run18TailRegionCount
import Run18TailRegionBand

/-! One threshold works simultaneously on any compact subset avoiding the lower transition set. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

theorem tailreg18_compact [NeZero n] {K : Set ℝ} (hK : IsCompact K)
    (hk : ∀ m ∈ K, 0 < m ∧ tailflat18Off n m) :
    ∃ δ > (0:ℝ), ∀ u ∈ Ioo 0 δ, ∀ h, centerlaw18M u h ∈ K →
      let l := rung18Index n (centerlaw18M u h)
      tailflat18Class n (1+u) h l ∧
      (∀ p : Fin (n+1) → ℝ, Orbit11Opt false (1+u) h p → (positiveSupport p).card = 1+l) ∧
      {p : Fin (n+1) → ℝ | Orbit11Opt false (1+u) h p}.ncard = (n+1)*n.choose l := by
  obtain ⟨δ,hd,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (tailreg18_local hK hk)
  refine ⟨δ,hd,?_⟩
  intro u hu h hh
  have hc := he hu h hh
  exact ⟨hc,fun p ho => ((hc.1 p).mp ho).2.2.support_card,tailreg18_count hc⟩

theorem tailreg18_single [NeZero n] (hp : 0 < m) (hx : tailflat18Off n m)
    (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    ∀ᶠ i in F, {p : Fin (n+1) → ℝ | Orbit11Opt false (1+b i) (f i) p}.ncard =
      (n+1)*n.choose (rung18Index n m) :=
  (tailflat18_exact hp hx hb hm).mono fun _ h => tailreg18_count h

end Selection
