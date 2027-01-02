import Run18TwinPlateauWindow

/-! The right-hand index is constant throughout each connected interval without a direct change, even across isolated ties. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]

theorem twinplateau18_local (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (he : h ∉ twinjump18E n α) :
    ∀ᶠ x in 𝓝 h, twinjump18J true n α x = twinjump18J true n α h := by
  obtain ⟨a,b,hl,hu,h₁,h₂⟩ := twinplateau18_window ha hh
  have heq : twinjump18J false n α h = twinjump18J true n α h :=
    Classical.byContradiction fun hn => he ⟨hh,hn⟩
  filter_upwards [isOpen_Ioo.mem_nhds hh,Ioo_mem_nhds hl hu] with x hx ht
  rcases lt_trichotomy x h with hlt|rfl|hgt
  · exact (twinplateau18_inner ha hx h₁ ⟨ht.1,hlt⟩ true).trans heq
  · rfl
  exact twinplateau18_inner ha hx h₂ ⟨hgt,ht.2⟩ true

theorem twinplateau18_result (ha : 1 < α) (hc : IsPreconnected s)
    (hs : s ⊆ Ioo 0 (log n) \ twinjump18E n α) (hx : x ∈ s) (hy : y ∈ s) :
    twinjump18J true n α x = twinjump18J true n α y := by
  have hd : ContinuousOn (twinjump18J true n α) s := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply tendsto_const_nhds.congr'
    exact (twinplateau18_local ha (hs ht).1 (hs ht).2).mono fun _ he => he.symm
  exact hc.constant hd hx hy

end Selection
