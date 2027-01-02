import Run18WideRankBounds
import Run18WideWindowResult

/-! The two-label phase starts immediately above zero. The upper endpoint is the first universal event unless the ambient dimension is two. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widerank18_binary :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ n : ℕ, ∀ h > (0:ℝ),
      2 ∈ trsupp18Sizes n u h ↔ 1 ≤ n ∧
        h ≤ if n = 1 then log 2 else rateuniversal18H 0 u := by
  filter_upwards [widewindow18_result 0,self_mem_nhdsWithin] with u hw hu
  intro n h hh
  rcases lt_trichotomy n 1 with hn|hn|hn
  · constructor
    · intro hk
      have := (widerank18_bounds hu hh hk).2.1
      omega
    exact fun hz => (hn.not_le hz.1).elim
  · subst n
    rw [if_pos rfl]
    constructor
    · intro hk
      exact ⟨le_rfl,by simpa using (widerank18_bounds hu hh hk).2.2⟩
    rintro ⟨_,hr⟩
    obtain ⟨k,hk⟩ := widerank18_exists (n:=1) hu ⟨hh,by simpa using hr⟩
    obtain ⟨hl,hb,_⟩ := widerank18_bounds hu hh hk
    exact (show k = 2 by omega) ▸ hk
  rw [if_neg hn.ne']
  have he := (hw.2 n (by omega) h hh).1
  constructor
  · exact fun hk => ⟨hn.le,he.mp ⟨2,hk,le_rfl⟩⟩
  rintro ⟨_,hr⟩
  obtain ⟨k,hk,hb⟩ := he.mpr hr
  have hl := (widerank18_bounds hu hh hk).1
  exact (show k = 2 by omega) ▸ hk

end Selection
