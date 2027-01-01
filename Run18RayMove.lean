import Run18RayLaw
import Run18RayLead

/-! At a larger order the entire maximizing orbit is forced by
optimality of the one-leader law at each level of the lower order. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {a b h w : ℝ}

theorem ray18_width (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (ho : Orbit11Opt true a h p) : gaussianWidth p ∈ Ioo 0 (orbit12Top n) := by
  have h₀ : 0 ≤ log (n:ℝ) := (hh.1.trans hh.2).le
  have he := orbit12_order n true ha
  have hu := Ioo_subset_Icc_self hh
  have hl : (0:ℝ) ∈ Icc 0 (log n) := ⟨le_rfl,h₀⟩
  have hr : log (n:ℝ) ∈ Icc 0 (log n) := ⟨h₀,le_rfl⟩
  rw [← ho.width12 ha]
  exact ⟨(orbit12_maps true ha hl).1.trans_lt (he hl hu hh.1),
    (he hu hr hh.2).trans_le (orbit12_maps true ha hr).2⟩

theorem Ray18All.atWidth (hQ : Ray18All n a) (ha : 1 < a)
    (hw : w ∈ Ioo 0 (orbit12Top n)) :
    ∃ q : Fin n → ℝ, Orbit12Winner true a w q ∧ TwoPattern q 1 (n-1) := by
  have h₀ := (hw.1.trans hw.2).le
  have he := orbit12_inverse_order n true ha
  have hu := Ioo_subset_Icc_self hw
  have hl : (0:ℝ) ∈ Icc 0 (orbit12Top n) := ⟨le_rfl,h₀⟩
  have hr : orbit12Top n ∈ Icc 0 (orbit12Top n) := ⟨h₀,le_rfl⟩
  have ht : orbit12Inverse true n a w ∈ Ioo 0 (log n) :=
    ⟨(orbit12_right true ha hl).1.1.trans_lt (he hl hu hw.1),
      (he hu hr hw.2).trans_le (orbit12_right true ha hr).1.2⟩
  obtain ⟨q,ho,hq⟩ := hQ _ ht
  refine ⟨q,(orbit12_dual ha).mpr ⟨?_,?_⟩,hq⟩
  · exact (ho.width12 ha).symm.trans (orbit12_right true ha hu).2
  rwa [ho.2.1]

theorem Ray18All.force (hQ : Ray18All n a) (ha : 1 < a) (hab : a < b)
    (hh : h ∈ Ioo 0 (log n)) (ho : Orbit11Opt true b h p) :
    TwoPattern p 1 (n-1) := by
  have hw := ray18_width (ha.trans hab) hh ho
  obtain ⟨q,hq,ht⟩ := hQ.atWidth ha hw
  have hp : Orbit12Winner true b (gaussianWidth p) p := by
    apply (orbit12_dual (ha.trans hab)).mpr
    rw [ho.2.1]
    exact ⟨rfl,ho⟩
  have he := ray18_move ha hab hw.1 hq ht hp
  have hs : TwoPattern (orbit12Sort p) 1 (n-1) := he ▸ ht.perm (Tuple.sort (-q))
  simpa only [orbit12Sort,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
    using hs.perm (Tuple.sort (-p)).symm

theorem Ray18All.mono (hQ : Ray18All n a) (ha : 1 < a) (hab : a < b) :
    Ray18All n b := by
  intro t ht
  obtain ⟨p,hp⟩ := orbit12_achieved (n := n) true (ha.trans hab) (Ioo_subset_Icc_self ht)
  exact ⟨p,hp,hQ.force ha hab ht hp⟩

end Selection
