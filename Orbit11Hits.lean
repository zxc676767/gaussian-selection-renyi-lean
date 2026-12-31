import Orbit11Extract

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {F : ℝ → ℝ} {a b x : ℝ}

def orbit11Zero (F : ℝ → ℝ) (a b : ℝ) :=
  let d := orbit11Trim F a b
  if F (a+d) = 0 then a+d else b-d

theorem orbit11_zero (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (ht : 0 < orbit11Trim F a b) :
    orbit11Zero F a b ∈ Ioo a b ∧ F (orbit11Zero F a b) = 0 := by
  obtain ⟨hl,hr,he⟩ := orbit11_extract hc ha hb ht
  dsimp only [orbit11Zero]
  split
  next h => exact ⟨hl,h⟩
  next h => exact ⟨hr,he.resolve_left h⟩

def orbit11Hits (F : ℝ → ℝ) : ℕ → ℝ → ℝ → Finset ℝ
  | 0, _, _ => ∅
  | d+1, a, b =>
    if 0 < orbit11Trim F a b then
      let x := orbit11Zero F a b
      insert x (orbit11Hits F d a x ∪ orbit11Hits F d x b)
    else ∅

theorem orbit11_hits_sound (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    {d : ℕ} (hx : x ∈ orbit11Hits F d a b) :
    x ∈ Ioo a b ∧ F x = 0 := by
  induction d generalizing a b with
  | zero => simp [orbit11Hits] at hx
  | succ d ih =>
    by_cases ht : 0 < orbit11Trim F a b
    · obtain ⟨hu,he⟩ := orbit11_zero hc ha hb ht
      have hv := orbit11_interior ha hb hu
      simp only [orbit11Hits,if_pos ht,Finset.mem_insert,Finset.mem_union] at hx
      rcases hx with h|h|h
      · rw [h]
        exact ⟨hu,he⟩
      · obtain ⟨⟨h₁,h₂⟩,h₃⟩ := ih ha hv.2.le h
        exact ⟨⟨h₁,h₂.trans hu.2⟩,h₃⟩
      obtain ⟨⟨h₁,h₂⟩,h₃⟩ := ih hv.1.le hb h
      exact ⟨⟨hu.1.trans h₁,h₂⟩,h₃⟩
    simp [orbit11Hits,ht] at hx

theorem orbit11_hits_size (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hx : x ∈ Ioo a b) (he : F x = 0) {d : ℕ} (hn : x ∉ orbit11Hits F d a b) :
    d ≤ (orbit11Hits F d a b).card := by
  induction d generalizing a b with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    have ht := (orbit11_hit hc ha hb).mpr ⟨x,hx,he⟩
    let u := orbit11Zero F a b
    have hu : u ∈ Ioo a b := (orbit11_zero hc ha hb ht).1
    have hv := orbit11_interior ha hb hu
    let L := orbit11Hits F d a u
    let R := orbit11Hits F d u b
    have heq : orbit11Hits F (d+1) a b = insert u (L ∪ R) := by
      rw [orbit11Hits,if_pos ht]
    have hno : u ∉ L ∪ R := by
      intro h
      rcases Finset.mem_union.mp h with h|h
      · exact lt_irrefl _ (orbit11_hits_sound hc ha hv.2.le h).1.2
      exact lt_irrefl _ (orbit11_hits_sound hc hv.1.le hb h).1.1
    rw [heq,Finset.mem_insert,Finset.mem_union] at hn
    rw [heq,Finset.card_insert_of_not_mem hno]
    apply Nat.succ_le_succ
    rcases lt_trichotomy x u with h|h|h
    · exact (ih ha hv.2.le ⟨hx.1,h⟩ (fun e => hn (Or.inr (Or.inl e)))).trans
        (Finset.card_le_card (show L ⊆ L ∪ R from fun _ h => Finset.mem_union.mpr (Or.inl h)))
    · exact (hn (Or.inl h)).elim
    exact (ih hv.1.le hb ⟨h,hx.2⟩ (fun e => hn (Or.inr (Or.inr e)))).trans
      (Finset.card_le_card (show R ⊆ L ∪ R from fun _ h => Finset.mem_union.mpr (Or.inr h)))

end Selection
