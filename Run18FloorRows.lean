import List12Endpoint
import Paper17Faces
import Orbit12Uniform

/-! Delete the zero coordinates of an entropy minimizer. The smaller law
continues to be a global minimum without imposing a support condition. -/
noncomputable section
open Real Set
namespace Selection

variable {n r : ℕ} [NeZero n] [NeZero r] {a h : ℝ} {p : Fin n → ℝ}

theorem floor18_delete (ha : 1 < a) (hp : Orbit11Opt false a h p)
    (hr : (positiveSupport p).card = r) :
    ∃ q : Fin r → ℝ, SameMasses p q ∧ Orbit11Opt false a h q ∧ ∀ j, 0 < q j := by
  obtain ⟨q,hq,hs⟩ := rank_copy hp.1 hr.le
  have hf := support_all_iff.mpr (hs.size12.symm.trans hr)
  refine ⟨q,hs,⟨hq,(hs.entropy_eq hp.1 hq ha).symm.trans hp.2.1,?_⟩,hf⟩
  have hm : IsMinOn gaussianWidth {v | Law v ∧ entropy a v = h} p := hp.2.2
  apply isMinOn_iff.mpr
  rintro t ⟨ht,he⟩
  have hrn : r ≤ n := by simpa [hr] using (positiveSupport p).card_le_univ
  have htn : (positiveSupport t).card ≤ n :=
    (show (positiveSupport t).card ≤ r by simpa using (positiveSupport t).card_le_univ).trans hrn
  obtain ⟨u,hu,hv⟩ := rank_copy ht htn
  exact (hs.width_eq hp.1 hq).symm.trans_le
    ((isMinOn_iff.mp hm u ⟨hu,(hv.entropy_eq ht hu ha).symm.trans he⟩).trans_eq
      (hv.width_eq ht hu).symm)

omit [NeZero n] in
theorem floor18_one {c : ℝ} (hc : (massClass p c).card = n-1)
    (hn : 1 < n) : ∃ i, ∀ j, j ≠ i → p j = c := by
  have hs : ((massClass p c)ᶜ : Finset (Fin n)).card = 1 := by
    rw [Finset.card_compl,Fintype.card_fin,hc]
    omega
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hs
  refine ⟨i,fun j hj => mem_massClass.mp ?_⟩
  by_contra hx
  have hv := Finset.mem_compl.mpr hx
  rw [hi,Finset.mem_singleton] at hv
  exact hj hv

theorem floor18_row (hn : 1 < n) (ha : 1 < a) (hp : Orbit11Opt false a h p)
    (hf : ∀ i, 0 < p i) :
    ∃ i : Fin n, ∃ c > (0:ℝ), ∀ j, j ≠ i → p j = c := by
  have hr := support_all_iff.mp hf
  have hl : IsLocalMinOn gaussianWidth (full10Face a h p) p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hp.2.2 q ⟨hq.1,hq.2.1⟩
  have h2 := (theorem170 ha hp.1 hp.2.1).1 hp.2.2
  rcases list12_row ha hp.1 hp.2.1 hl h2 with ⟨k,l,_,hl,x,y,ht⟩|⟨l,_,x,y,ht⟩
  · have he := ht.support_card.symm.trans hr
    by_cases h : l = 0
    · have hx : massClass p x = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [ht.2.2.1,Fintype.card_fin]; omega)
      exact ⟨(0 : Fin n),x,ht.px,fun j _ =>
        mem_massClass.mp (by rw [hx];exact Finset.mem_univ _)⟩
    obtain ⟨i,hi⟩ := floor18_one (p := p) (c := x) (by rw [ht.2.2.1];omega) hn
    exact ⟨i,x,ht.px,hi⟩
  have he := ht.support_card.symm.trans hr
  obtain ⟨i,hi⟩ := floor18_one (p := p) (c := y) (by rw [ht.2.2.2.1];omega) hn
  exact ⟨i,y,ht.1,hi⟩

end Selection
