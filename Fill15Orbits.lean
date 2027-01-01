import Fill15Keys

noncomputable section
open Set Real
namespace Selection

def Fill15Orbit {n : ℕ} (α h : ℝ) (p : Fin n → ℝ) (j : ℕ) : Prop :=
  ∃ k m, ∃ S : Orbit11Strip false n k 0 m h, fill15Code k m = j ∧
    ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h (1/2) S.1 ∘ σ

variable {n k m i j : ℕ} {α h : ℝ} {p q : Fin n → ℝ}

theorem Fill15Orbit.unique (hp : Fill15Orbit α h p i) (hq : Fill15Orbit α h p j)
    (ha : 1 < α) : i = j := by
  obtain ⟨a,b,S,rfl,σ,hp⟩ := hp
  obtain ⟨c,d,T,rfl,τ,hq⟩ := hq
  have hu : (1:ℝ)/2 ∈ Ioo 0 1 := by norm_num
  have h1 := (S.pattern ha hu).perm σ
  have h2 := (T.pattern ha hu).perm τ
  rw [← hp] at h1
  rw [← hq] at h2
  obtain ⟨rfl,_,rfl⟩ := h1.unique h2
  rfl

theorem Fill15Orbit.perm (hp : Fill15Orbit α h p i) (hq : Fill15Orbit α h q i) :
    ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  obtain ⟨a,b,S,rfl,σ,hp⟩ := hp
  obtain ⟨c,d,T,e,τ,hq⟩ := hq
  have ht := fill15_read T
  rw [e,fill15_read S] at ht
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ht
  refine ⟨σ.trans τ.symm,?_⟩
  rw [hp,hq]
  ext x
  simp

theorem fill15_represent (hi : i ∈ fill15Keys n α h) :
    ∃ p : Fin n → ℝ, Fill15Orbit α h p i := by
  obtain ⟨he,S,_⟩ := fill15_key.mp hi
  exact ⟨_,_,_,S,he,Equiv.refl _,rfl⟩

theorem fill15_bound (hh : 0 < h) :
    (fill15Keys n α h).card ≤
      (fill15Top n α h + 1 - ⌈exp h⌉₊) +
      (if 3 ≤ ⌈exp h⌉₊ ∧ h < log ⌈exp h⌉₊ then 1 else 0) := by
  let L := Finset.Icc ⌈exp h⌉₊ (fill15Top n α h)
  have hm : (fill15Keys n α h) ⊆ insert 0 L := by
    intro i hi
    simp only [Finset.mem_insert,L,Finset.mem_Icc]
    rcases fill15_range (fill15_key.mp hi) with H|H
    · exact Or.inl H.1
    exact Or.inr ((list12_slot_iff hh).mp H.2.1)
  have hs : L.card = fill15Top n α h + 1 - ⌈exp h⌉₊ := Nat.card_Icc _ _
  rw [←hs]
  split
  · exact (Finset.card_le_card hm).trans (Finset.card_insert_le _ _)
  next hbad =>
    rw [Nat.add_zero]
    apply Finset.card_le_card
    intro i hi
    rcases fill15_range (fill15_key.mp hi) with H|H
    · exact (hbad ⟨H.2.1,H.2.2.1⟩).elim
    exact Finset.mem_Icc.mpr ((list12_slot_iff hh).mp H.2.1)

end Selection