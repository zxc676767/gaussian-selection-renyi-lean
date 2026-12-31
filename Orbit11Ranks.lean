import Orbit11Rows
import Rank8Shape
import RepeatLabel

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {p : Fin n → ℝ} {x y z : ℝ}

namespace Orbit11Levels
variable (L : Orbit11Levels p k l m x y z)
include L

theorem three (hl : 0 < l) : (positiveMasses p).card = 3 := by
  obtain ⟨i,hi⟩ := L.exists_a
  obtain ⟨j,hj⟩ := L.exists_b hl
  obtain ⟨r,hr⟩ := L.exists_c
  have hx := ((L.pos.trans L.low).trans L.top).trans_eq hi.symm
  have hy := (L.pos.trans L.low).trans_eq hj.symm
  have hz := L.pos.trans_eq hr.symm
  have he : positiveMasses p = {x,y,z} := by
    ext a
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro ha
      obtain ⟨v,hv,rfl⟩ := mem_positiveMasses.mp ha
      exact (L.cover v).imp_right fun hw => hw.imp_right fun e => e.resolve_right hv.ne'
    rintro (rfl|rfl|rfl)
    · exact mem_positiveMasses.mpr ⟨i,hx,hi⟩
    · exact mem_positiveMasses.mpr ⟨j,hy,hj⟩
    exact mem_positiveMasses.mpr ⟨r,hz,hr⟩
  rw [he]
  simp [L.low.ne',L.top.ne',(L.low.trans L.top).ne']

theorem two (hl : l = 0) : TwoMass p k m x z := by
  refine ⟨L.pos,L.low.trans L.top,L.cardA,L.cardC,?_⟩
  exact fun i => (L.cover i).imp_right fun h => h.resolve_left (L.noe_b hl i)

theorem no_middle (hc : (positiveMasses p).card ≤ 2) : l = 0 := by
  by_contra h
  rw [L.three (Nat.pos_of_ne_zero h)] at hc
  omega

theorem rank_max (hc : rankUpper p) : k = 1 ∧ l = 0 := by
  obtain ⟨i,hi⟩ := L.exists_a
  obtain ⟨j,hj⟩ := L.exists_c
  have hji := hj.trans_lt ((L.low.trans L.top).trans_eq hi.symm)
  have hu : ∃! r, p r = x := by
    refine ⟨i,hi,?_⟩
    intro r hr
    exact of_not_not (fun h => hc.2 j i hji ⟨r,i,h,hr.trans hi.symm,rfl⟩)
  exact ⟨L.cardA.symm.trans (orbit11_class_one hu),L.no_middle hc.1⟩

theorem rank_min (hc : smallEnd p) : l = 0 ∧ m = 1 := by
  obtain ⟨i,hi⟩ := L.exists_a
  obtain ⟨j,hj⟩ := L.exists_c
  have hji := hj.trans_lt ((L.low.trans L.top).trans_eq hi.symm)
  obtain ⟨h2,hno⟩ := smallEnd_no_repeat hc
  have hu : ∃! r, p r = z := by
    refine ⟨j,hj,?_⟩
    intro r hr
    exact of_not_not (fun h => hno j r i (L.pos.trans_eq hj.symm) (Ne.symm h)
      (hj.trans hr.symm) hji)
  exact ⟨L.no_middle h2,L.cardC.symm.trans (orbit11_class_one hu)⟩

end Orbit11Levels

end Selection
