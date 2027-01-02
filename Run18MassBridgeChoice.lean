import Run18MassBridgeBack
import Run18MassBridgeFeasible

/-! The finite comparison rule and the coverage of actual minimizing laws modulo permutation. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {r j : ℕ} {p q : Fin n → ℝ} {right : Bool}

def MassBridge18Win (n : ℕ) (α h : ℝ) (right : Bool) (m : ℕ) :=
  MassList18Valid n h right m ∧ ∀ t j, MassList18Valid n h t j →
    masslist18C right m α h ≤ masslist18C t j α h

variable [NeZero n]

theorem massbridge18_cover (ha : 1 < α) (hh : 0 < h) (hp : Orbit11Opt false α h p) :
    ∃ right m, MassBridge18Win n α h right m ∧
      ∃ σ : Equiv.Perm (Fin n), p = masslist18P n right m α h ∘ σ := by
  obtain ⟨k,l,S,_,_,σ,he⟩ := (gaussian15_distribution ha).mp hp
  obtain ⟨r,j,hv,_,hf,_⟩ := massbridge18_back ha hh S
  rw [← hf] at he
  have hw := (massbridge18_feasible ha hv).2.2.1
  have hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p := hp.2.2
  have he' : gaussianWidth p = masslist18C r j α h :=
    (congrArg gaussianWidth he).trans ((gaussianWidth_perm _ σ).trans hw)
  refine ⟨r,j,⟨hv,?_⟩,σ,he⟩
  intro t i ht
  obtain ⟨hl,hu,hg,_⟩ := massbridge18_feasible ha ht
  exact he'.symm.trans_le ((isMinOn_iff.mp hm _ ⟨hl,hu⟩).trans_eq hg)

theorem massbridge18_opt (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hw : MassBridge18Win n α h right m) :
    Orbit11Opt false α h (masslist18P n right m α h) := by
  obtain ⟨p,hp⟩ := orbit11_min_achieved (n:=n) ha (Ioo_subset_Icc_self hh)
  obtain ⟨t,i,hi,σ,he⟩ := massbridge18_cover ha hh.1 hp
  obtain ⟨hl,hu,hg,_⟩ := massbridge18_feasible ha hw.1
  have hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p := hp.2.2
  have he' : gaussianWidth p = masslist18C t i α h :=
    (congrArg gaussianWidth he).trans ((gaussianWidth_perm _ σ).trans
      (massbridge18_feasible ha hi.1).2.2.1)
  exact ⟨hl,hu,isMinOn_iff.mpr fun q hq =>
    hg.trans_le ((hw.2 t i hi.1).trans (he'.symm.trans_le (isMinOn_iff.mp hm q hq)))⟩

end Selection
