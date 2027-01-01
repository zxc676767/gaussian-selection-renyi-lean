import Run18FloorExceptional
import Run18FloorRows
import Run18FloorAtom

/-! A global minimum outside the P class stays in the strict one-large
class when moved to its own support. -/
noncomputable section
open Real Set Finset
namespace Selection

theorem floor18_transfer {b h : ℝ} (hb : 0 < b) (ht : Floor18Bad b h) :
    ∃ (r : ℕ) (_ : NeZero r) (q : Fin r → ℝ) (i : Fin r) (c : ℝ),
      2 < r ∧ Orbit11Opt false (1+b) h q ∧ Floor18Atom q i c ∧ c < q i := by
  obtain ⟨n,hn,p,hp,he⟩ := ht
  letI : NeZero n := hn
  have ha : 1 < 1+b := by linarith only [hb]
  have hl : IsLocalMinOn gaussianWidth (full10Face (1+b) h p) p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hp.2.2 q ⟨hq.1,hq.2.1⟩
  have h2 := (theorem170 ha hp.1 hp.2.1).1 hp.2.2
  rcases list12_row ha hp.1 hp.2.1 hl h2 with hsmall|⟨l,hL,x,y,hm⟩
  · exact (he hsmall).elim
  let r := (positiveSupport p).card
  have hr : r = 1+l := hm.support_card
  letI : NeZero r := ⟨by omega⟩
  obtain ⟨q,⟨e,hh⟩,hq,hf⟩ := floor18_delete (r := r) ha hp rfl
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hm.2.2.1
  have hx : p k = x := mem_massClass.mp (by rw [hk];exact mem_singleton_self _)
  let u : ↥(positiveSupport p) := ⟨k,mem_positiveSupport.mpr (hx.symm ▸ hm.px)⟩
  refine ⟨r,inferInstance,q,(e u).val,y,by omega,hq,⟨hq.1,hf,hm.1,?_⟩,
    hm.2.1.trans_eq (hx.symm.trans (hh u))⟩
  intro j hj
  let v : ↥(positiveSupport q) := ⟨j,mem_positiveSupport.mpr (hf j)⟩
  let a := e.symm v
  have hj' : p a = q j := (hh a).trans (congrArg (fun t : ↥(positiveSupport q) => q t)
    (e.apply_symm_apply v))
  rcases hm.2.2.2.2 a with h|h|h
  · have hh' := mem_massClass.mpr h
    rw [hk,Finset.mem_singleton] at hh'
    have he' : a = u := Subtype.ext hh'
    exact (hj (congrArg Subtype.val ((e.apply_symm_apply v).symm.trans
      (congrArg e he')))).elim
  · exact hj'.symm.trans h
  exact ((hf j).ne' (hj'.symm.trans h)).elim

end Selection
