import Run18OrderSplitLevel
import Run18OrderSplitAway
import Run18OrderMaxResult

/-! Use a higher order at the prescribed normalized mass to rule out every equal-tail maximizer, without a compact upper bound on the actual mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem ordsplit18_move (hc : 1 ≤ c) (hb : ordsplit18Base c m t)
    (hu : u ∈ Ioc 0 t) (hh : h ∈ Ioc 0 (log 2)) (he : h < ordupper18H t m)
    (hm : m ≤ centerlaw18M u h) : ordsplit18All c u h := by
  rcases hm.eq_or_lt with he'|hl
  · exact (hb u hu).2 h he'.symm
  intro p hp
  obtain ⟨v,hv,hv'⟩ := ordupper18_result hu.1 hu.2 (fun w hw => (hb w hw).1)
    hp.1 hp.2.1 he hl
  have ht := (hb v ⟨hu.1.trans hv.1,hv.2.le⟩).2 _ hv'
  exact ordmax18_exclude hc (lt_add_of_pos_right _ hu.1) (add_lt_add_left hv.1 1) hh hp ht

theorem ordsplit18_whole (hc : 1 ≤ c) (hm : 0 < m) (ht : splitgain18Threshold c < m) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h ∈ Ioc 0 (log 2),
      m ≤ centerlaw18M u h → ordsplit18All c u h := by
  obtain ⟨t,hp,hb⟩ := ordsplit18_base hc hm ht
  have he := ordupper18_pos hp (hb t ⟨hp,le_rfl⟩).1 hm
  have hs : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioc 0 t := Ioc_mem_nhdsGT hp
  filter_upwards [hs,ordsplit18_away hc he] with u hu hf
  intro h hh hl
  rcases lt_or_ge h (ordupper18H t m) with ha|ha
  · exact ordsplit18_move hc hb hu hh ha hl
  exact hf h hh ha

end Selection
