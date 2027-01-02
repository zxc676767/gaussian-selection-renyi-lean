import Run18OrderLevelMove

/-! One fixed entropy interval and one order interval suffice for both unbounded outer mass regions. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def ordlevel18Ends (n : ℕ) (u h : ℝ) :=
  (centerlaw18M u h ≤ tailtie18Mid 0 → tailflat18Class n (1+u) h 1) ∧
    (tailtie18Mid (n-1) ≤ centerlaw18M u h → tailflat18Class n (1+u) h n)

theorem ordlevel18_result (n : ℕ) [NeZero n] :
    ∃ ε > (0 : ℝ), ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h ∈ Ioo 0 ε, ordlevel18Ends n u h := by
  obtain ⟨t,ht,hb⟩ := ordlevel18_base n
  have hd := (hb t ⟨ht,le_rfl⟩).1
  have he := ordupper18_pos ht hd (ordlevel18_pos (n-1))
  refine ⟨min (log 2) (ordupper18H t (tailtie18Mid (n-1))),
    lt_min (log_pos (by norm_num)) he,?_⟩
  have hs : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioc 0 t := Ioc_mem_nhdsGT ht
  filter_upwards [hs] with u hu
  intro h hh
  have hl := lt_min_iff.mp hh.2
  have hh' : h ∈ Ioo 0 (log 2) := ⟨hh.1,hl.1⟩
  exact ⟨ordlevel18_left hb hu hh',ordlevel18_right hb hu hh' hl.2⟩

end Selection
