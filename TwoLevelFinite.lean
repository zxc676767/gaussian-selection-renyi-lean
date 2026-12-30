import TwoLevelLaw

/-! Include the one-level cases. The set of sorted representatives of
laws with at most two positive values at one entropy is finite, even at
the logarithms of integers. -/
noncomputable section
open Finset
namespace Selection
variable {n k l : ℕ} {p q : Fin n → ℝ} {x y α h : ℝ}

theorem massPattern_small (hp : Law p) (ht : (positiveMasses p).card ≤ 2) :
    ∃ k l : ℕ, 0 < k ∧ k+l ≤ n ∧ TwoPattern p k l := by
  rcases ht.eq_or_lt with he | he
  · obtain ⟨k,l,hk,_,hn,hs⟩ := (twoMasses_iff hp).mp he
    exact ⟨k,l,hk,hn,hs⟩
  obtain ⟨i,hi⟩ := card_pos.mp (support_pos hp)
  have hi' := mem_positiveSupport.mp hi
  have hmem := (mem_positiveMasses (x := p i) (p := p)).mpr ⟨i,hi',rfl⟩
  have huniq : ∀ j, 0 < p j → p j = p i := by
    intro j hj
    exact card_le_one.mp (show (positiveMasses p).card ≤ 1 from Nat.le_of_lt_succ he)
      (p j) (mem_positiveMasses.mpr ⟨j,hj,rfl⟩) (p i) hmem
  have hy : massClass p (p i / 2) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro j hj
    have heq := mem_massClass.mp hj
    have hh := huniq j (by linarith)
    linarith
  have hs : 0 < (massClass p (p i)).card := card_pos.mpr ⟨i,mem_massClass.mpr rfl⟩
  refine ⟨(massClass p (p i)).card,0,hs,?_,p i,p i / 2,by linarith,by linarith,
    rfl,by rw [hy,card_empty],?_⟩
  · simpa using (massClass p (p i)).card_le_univ
  intro j
  rcases (hp.1 j).eq_or_lt with hj | hj
  · exact Or.inr (Or.inr hj.symm)
  exact Or.inl (huniq j hj)

theorem TwoMass.replaceEmpty (ht : TwoMass p k 0 x y) :
    TwoMass p k 0 x (x/2) := by
  have hx := ht.px
  have hh : ∀ i, p i = x ∨ p i = 0 := by
    intro i
    have hn : p i ≠ y := by
      intro he
      have he' := card_pos.mpr (show (massClass p y).Nonempty from ⟨i,mem_massClass.mpr he⟩)
      rw [ht.2.2.2.1] at he'
      exact lt_irrefl _ he'
    exact (ht.2.2.2.2 i).imp_right fun hi => hi.resolve_left hn
  refine ⟨by linarith,by linarith,ht.2.2.1,?_,fun i => (hh i).imp_right Or.inr⟩
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_not_mem.mpr
  intro i hi
  have he := mem_massClass.mp hi
  rcases hh i with hv | hv <;> linarith

theorem TwoMass.emptyValue (ht : TwoMass p k 0 x y) (hp : Law p) :
    x = (k:ℝ)⁻¹ := by
  have he : (k:ℝ)*x = 1 := by simpa using ht.total.mp hp
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact he)

theorem TwoMass.emptyEntropy (ht : TwoMass p k 0 x y) (hp : Law p)
    (hα : 1 < α) : entropy α p = Real.log k := by
  have he : (positiveSupport p).card = k := by simpa using ht.support_card
  rw [← he,entropy_eq_log_support_iff hp hα]
  intro i hi
  rw [he]
  rw [ht.support, card_eq_zero.mp ht.2.2.2.1, union_empty] at hi
  exact (mem_massClass.mp hi).trans (ht.emptyValue hp)

theorem pattern_sorted_unique (hk : 0 < k) (hα : 1 < α)
    (hp : Law p) (he : entropy α p = h) (ht : TwoPattern p k l) (hs : Antitone p)
    (hq : Law q) (he' : entropy α q = h) (ht' : TwoPattern q k l) (hs' : Antitone q) :
    p = q := by
  obtain ⟨x,y,hxy⟩ := ht
  obtain ⟨u,v,huv⟩ := ht'
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [hxy.replaceEmpty.ranked hs,huv.replaceEmpty.ranked hs',
      hxy.emptyValue hp,huv.emptyValue hq]
  obtain ⟨a,ha,hx,hy⟩ := hxy.root hk hl hα hp he
  obtain ⟨hu,hv⟩ := ha.identify hk hl hα huv hq he'
  rw [hxy.ranked hs,huv.ranked hs',hx,hy,hu,hv]


def twoList (n : ℕ) (α h : ℝ) : Set (Fin n → ℝ) :=
  {p | Law p ∧ entropy α p = h ∧ (positiveMasses p).card ≤ 2 ∧ Antitone p}

theorem twoList_finite (n : ℕ) (hα : 1 < α) (h : ℝ) :
    (twoList n α h).Finite := by
  let C := fun k l : Fin (n+1) => {p : Fin n → ℝ | 0 < k.val ∧ Law p ∧ entropy α p = h ∧
    TwoPattern p k.val l.val ∧ Antitone p}
  have hf : (⋃ k, ⋃ l, C k l).Finite := by
    apply Set.finite_iUnion
    intro k
    apply Set.finite_iUnion
    intro l
    apply Set.Subsingleton.finite
    rintro p ⟨hk,hp,he,ht,hs⟩ q ⟨_,hq,he',ht',hs'⟩
    exact pattern_sorted_unique hk hα hp he ht hs hq he' ht' hs'
  refine hf.subset ?_
  rintro p ⟨hp,he,ht,hs⟩
  obtain ⟨k,l,hk,hn,hm⟩ := massPattern_small hp ht
  exact Set.mem_iUnion.mpr ⟨⟨k,by omega⟩,Set.mem_iUnion.mpr
    ⟨⟨l,by omega⟩,hk,hp,he,hm,hs⟩⟩

theorem small_of_pair (p : Fin n → ℝ) (x y : ℝ)
    (h : ∀ i ∈ positiveSupport p, p i = x ∨ p i = y) : (positiveMasses p).card ≤ 2 := by
  have hs : positiveMasses p ⊆ {x,y} := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_positiveMasses.mp hz
    rw [mem_insert,mem_singleton]
    exact h i (mem_positiveSupport.mpr hi)
  apply (card_le_card hs).trans
  by_cases he : x = y
  · subst x
    simp
  rw [card_insert_of_not_mem (by simpa using he),card_singleton]

theorem TwoMass.small (ht : TwoMass p k l x y) : (positiveMasses p).card ≤ 2 := by
  apply small_of_pair p x y
  intro i hi
  exact (ht.2.2.2.2 i).imp_right fun h => h.resolve_right (mem_positiveSupport.mp hi).ne'

theorem twoList_orbit (hα : 1 < α) (hp : Law p) (he : entropy α p = h)
    (ht : (positiveMasses p).card ≤ 2) :
    ∃ q ∈ twoList n α h, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  obtain ⟨k,l,_,hn,x,y,hm⟩ := massPattern_small hp ht
  have hr := rankedMass_two hn hm.1 hm.2.1
  have hq := hr.total.mpr (hm.total.mp hp)
  have he' : entropy α (rankedMass n k l x y) = h := by
    rw [entropy_fiber_eq_power hq hα]
    rw [entropy_fiber_eq_power hp hα] at he
    have hz := Real.zero_rpow (show α ≠ 0 by linarith)
    exact (hr.sum (fun s => s ^ α) hz).trans ((hm.sum (fun s => s ^ α) hz).symm.trans he)
  exact ⟨_,⟨hq,he',hr.small,rankedMass_antitone _ _ _ hm.1 hm.2.1⟩,hr.permutation hm⟩

theorem twoList_nonempty (hn : 0 < n) (hα : 1 < α) (hh : h ∈ Set.Icc 0 (Real.log n)) :
    (twoList n α h).Nonempty := by
  rcases hh.1.eq_or_lt with h0 | h0
  · obtain ⟨p,hp,he⟩ := (entropy_attainable_iff hn hα h).mpr hh
    have hs := (entropy_eq_zero_iff hp hα).mp (he.trans h0.symm)
    have ht : (positiveMasses p).card ≤ 2 :=
      (card_image_le.trans (by rw [hs]; norm_num))
    obtain ⟨q,hq,_⟩ := twoList_orbit hα hp he ht
    exact ⟨q,hq⟩
  let i : Fin n := ⟨0,hn⟩
  obtain ⟨p,hp,hs,he,x,y,_,_,hm⟩ := entropy_on_support (mem_univ i) hα h0 (by simpa using hh.2)
  have ht : (positiveMasses p).card ≤ 2 := by
    apply small_of_pair p x y
    intro j _
    rw [hm j (mem_univ j)]
    split <;> simp
  obtain ⟨q,hq,_⟩ := twoList_orbit hα hp he ht
  exact ⟨q,hq⟩

end Selection
