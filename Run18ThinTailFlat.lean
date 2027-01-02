import Run18TailFlatPattern
import Run18StarBoundPrice

/-! All active followers of a minimizer share the full tail mass, with the number of active labels counted exactly. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem thintail18_flat (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2))
    (ho : Orbit11Opt false a h p) (hj : ∀ k, p k ≤ p j) :
    1 ≤ ((star18Set p j).card : ℝ) ∧
    ∀ i ∈ star18Set p j, p i = (1-p j)/((star18Set p j).card : ℝ) := by
  obtain ⟨l,hl,_,x,y,ht⟩ := tailflat18_pattern ha hh ho hj
  have hx := tailflat18_top ht Nat.one_pos hj
  have hh' := (tailflat18_head ho.1 ha ho.2.1 hh.2 hj).2
  have hc : (star18Set p j).card = l := by
    rw [star18Set,Finset.card_erase_of_mem (mem_positiveSupport.mpr (tailmass18_pos ho.1 hj)),
      ht.support_card]
    omega
  rw [hc]
  refine ⟨by exact_mod_cast hl,?_⟩
  intro i hi
  obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hi
  have hy : p i = y := by
    rcases ht.2.2.2.2 i with he|he|he
    · exact ((hh' i hne).ne (he.trans hx.symm)).elim
    · exact he
    exact ((mem_positiveSupport.mp hp).ne' he).elim
  have hm := ht.total.mp ho.1
  rw [Nat.cast_one,one_mul] at hm
  rw [hy,hx,eq_div_iff (Nat.cast_pos.mpr hl).ne']
  linarith only [hm]

end Selection
