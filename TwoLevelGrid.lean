import TwoLevelFinite

/-! A parameter-only index set for the sorted finite comparison.
An index is (number of largest atoms, number of positive atoms).
The uniform case is the diagonal. Every row and column label is an
integer and no search in the space of distributions is needed. -/
noncomputable section
open Finset
namespace Selection
variable {n k l r u v : ℕ} {p : Fin n → ℝ} {α h : ℝ}

theorem TwoPattern.index_unique (ht : TwoPattern p k l) (ht' : TwoPattern p u v)
    (hk : 0 < k) (hu : 0 < u) : k = u ∧ l = v := by
  have hsum := ht.support_card.symm.trans ht'.support_card
  obtain ⟨x,y,hxy⟩ := ht
  obtain ⟨z,w,hzw⟩ := ht'
  obtain ⟨i,hi⟩ := card_pos.mp (hxy.2.2.1.symm ▸ hk : 0 < (massClass p x).card)
  obtain ⟨j,hj⟩ := card_pos.mp (hzw.2.2.1.symm ▸ hu : 0 < (massClass p z).card)
  have hxz : x ≤ z := by
    rw [← mem_massClass.mp hi]
    rcases hzw.2.2.2.2 i with h | h | h
    · exact h.le
    · exact h.trans_le hzw.2.1.le
    exact h.trans_le hzw.px.le
  have hzx : z ≤ x := by
    rw [← mem_massClass.mp hj]
    rcases hxy.2.2.2.2 j with h | h | h
    · exact h.le
    · exact h.trans_le hxy.2.1.le
    exact h.trans_le hxy.px.le
  have he : k = u := by
    rw [← hxy.2.2.1, ← hzw.2.2.1, le_antisymm hxz hzx]
  exact ⟨he, by omega⟩

def twoIndex (n : ℕ) (h : ℝ) (b : ℕ × ℕ) : Prop :=
  0 < b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ n ∧
    ((b.1 = b.2 ∧ h = Real.log b.1) ∨ (Real.log b.1 < h ∧ h < Real.log b.2))

theorem twoIndex_of_pattern (hα : 1 < α) (hp : Law p) (he : entropy α p = h)
    (ht : TwoPattern p k l) (hk : 0 < k) : twoIndex n h (k,k+l) := by
  have hn : k+l ≤ n := by
    rw [← ht.support_card]
    simpa using (positiveSupport p).card_le_univ
  refine ⟨hk,Nat.le_add_right _ _,hn,?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · obtain ⟨x,y,hxy⟩ := ht
    exact Or.inl ⟨rfl,he.symm.trans (hxy.emptyEntropy hp hα)⟩
  · have hr := (twoPattern_feasible n hk hl hα).mp ⟨p,hp,he,ht⟩
    exact Or.inr ⟨hr.2.1, by simpa using hr.2.2⟩

theorem twoIndex_realized (hα : 1 < α) (hi : twoIndex n h (k,r)) :
    ∃! p ∈ twoList n α h, TwoPattern p k (r-k) := by
  change 0 < k ∧ k ≤ r ∧ r ≤ n ∧
    ((k = r ∧ h = Real.log k) ∨ (Real.log k < h ∧ h < Real.log r)) at hi
  obtain ⟨hk,hkr,hr,hi⟩ := hi
  have hex : ∃ p ∈ twoList n α h, TwoPattern p k (r-k) := by
    rcases hi with ⟨rfl,rfl⟩ | ⟨lo,up⟩
    · have hK : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
      have hv := inv_pos.mpr hK
      have hx : 0 < (k:ℝ)⁻¹/2 := by linarith
      have hy : (k:ℝ)⁻¹/2 < (k:ℝ)⁻¹ := by linarith
      have ht := rankedMass_two (n := n) (k := k) (l := 0) hr hx hy
      have hp := ht.total.mpr (by simp [hK.ne'])
      rw [Nat.sub_self]
      exact ⟨_,⟨hp,ht.emptyEntropy hp hα,ht.small,rankedMass_antitone _ _ _ hx hy⟩,_,_,ht⟩
    · have hlt : k < r := lt_of_le_of_ne hkr (by rintro rfl; exact lt_asymm lo up)
      have hl : 0 < r-k := Nat.sub_pos_of_lt hlt
      have hu : h < Real.log ((k:ℝ)+(↑(r-k):ℝ)) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hkr]
        exact up
      obtain ⟨p,⟨hp,he,ht,hs,_⟩,_⟩ := twoPattern_classification hk hl
        (n := n) (by omega) hα lo hu
      obtain ⟨x,y,hxy⟩ := ht
      exact ⟨p,⟨hp,he,hxy.small,hs⟩,x,y,hxy⟩
  obtain ⟨p,hs,ht⟩ := hex
  refine ⟨p,⟨hs,ht⟩,?_⟩
  rintro q ⟨hq,hu⟩
  exact pattern_sorted_unique hk hα hq.1 hq.2.1 hu hq.2.2.2 hs.1 hs.2.1 ht hs.2.2.2


theorem twoIndex_unique (hα : 1 < α) (hp : p ∈ twoList n α h) :
    ∃! b : ℕ × ℕ, twoIndex n h b ∧ TwoPattern p b.1 (b.2-b.1) := by
  obtain ⟨k,l,hk,_,ht⟩ := massPattern_small hp.1 hp.2.2.1
  refine ⟨(k,k+l),⟨twoIndex_of_pattern hα hp.1 hp.2.1 ht hk,?_⟩,?_⟩
  · simpa using ht
  rintro ⟨u,r⟩ ⟨hi,hu⟩
  obtain ⟨h₁,h₂⟩ := ht.index_unique hu hk hi.1
  have hur : u ≤ r := hi.2.1
  change k = u at h₁
  change l = r-u at h₂
  exact Prod.ext h₁.symm (show r = k+l by omega)

/-- An actual bijection from the integer test to the sorted candidates. -/
theorem twoIndex_bijection (n : ℕ) (hα : 1 < α) (h : ℝ) :
    ∃ e : {b // twoIndex n h b} ≃ ↥(twoList n α h),
      ∀ b, TwoPattern (e b).val b.val.1 (b.val.2 - b.val.1) := by
  let ind := {b // twoIndex n h b}
  have hex (b : ind) : ∃! p ∈ twoList n α h,
      TwoPattern p b.val.1 (b.val.2 - b.val.1) := twoIndex_realized hα b.property
  let f : ind → ↥(twoList n α h) := fun b =>
    ⟨(hex b).exists.choose, (hex b).exists.choose_spec.1⟩
  have hf (b : ind) : TwoPattern (f b).val b.val.1 (b.val.2 - b.val.1) :=
    (hex b).exists.choose_spec.2
  have hinj : Function.Injective f := by
    intro b c he
    have hc := hf c
    rw [← he] at hc
    exact Subtype.ext ((twoIndex_unique hα (f b).property).unique
      ⟨b.property,hf b⟩ ⟨c.property,hc⟩)
  have hsur : Function.Surjective f := by
    intro p
    obtain ⟨b,⟨hi,ht⟩,_⟩ := twoIndex_unique hα p.property
    let i : ind := ⟨b,hi⟩
    exact ⟨i,Subtype.ext ((hex i).unique ⟨(f i).property,hf i⟩ ⟨p.property,ht⟩)⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsur⟩,hf⟩

end Selection
