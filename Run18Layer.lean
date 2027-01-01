import Run18Hits

/-! Every layer admits an exact labeled count before taking any
completeness assumption. -/
noncomputable section
open Real Set
namespace Selection

variable {n k l d : ℕ} [NeZero n] {a h : ℝ}

def run18Slice (n : ℕ) [NeZero n] (a h : ℝ) (d : ℕ) (r : ℕ × ℕ) :=
  run18Part n a h r ∩ (upper17Roster n a h d : Set (Fin n → ℝ))

def run18Decoder (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hr : (k,l) ∈ fill15UpperRows n h) (d : ℕ)
    (q : Orbit11Block n k l (n-(k+l)) × ↥(run18Hits n k l a h d)) :
    ↥(run18Slice n a h d (k,l)) :=
  let hs := run18_hits_sound ha hh hr q.1 q.2.property
  ⟨run18Ray a h q.1 q.2,run18_realize ha q.1 hs.1,hs.2⟩

theorem run18_bij (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hr : (k,l) ∈ fill15UpperRows n h) (d : ℕ) :
    Function.Bijective (run18Decoder ha hh hr d) := by
  constructor
  · intro x y he
    have h₁ := (run18_hits_sound ha hh hr x.1 x.2.property).1.1
    have h₂ := (run18_hits_sound ha hh hr y.1 y.2.property).1.1
    have he' := run18_inj ha (B := x.1) (C := y.1) h₁ h₂ (congrArg Subtype.val he)
    exact Prod.ext he'.1 (Subtype.ext he'.2)
  intro q
  have hn : k+l < n := (Finset.mem_filter.mp hr).2
  have hp : q.val ∈ run18Winners n k l (n-(k+l)) a h := q.property.1
  obtain ⟨B,u,hu,he⟩ := run18_extract ha hh (Nat.sub_pos_of_lt hn) hp
  have hq : run18Ray a h B u ∈ upper17Roster n a h d := by
    rw [he]
    exact q.property.2
  exact ⟨⟨B,u,run18_hits_back ha hh B hu hq⟩,Subtype.ext he⟩

theorem run18_slice_count (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hr : (k,l) ∈ fill15UpperRows n h) (d : ℕ) :
    (run18Slice n a h d (k,l)).ncard =
      n.choose k * (n-k).choose l * (run18Hits n k l a h d).card := by
  have hn : k+l < n := (Finset.mem_filter.mp hr).2
  have he := Nat.card_congr (Equiv.ofBijective _ (run18_bij ha hh hr d))
  have hc : Nat.card ↥(run18Hits n k l a h d) = (run18Hits n k l a h d).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [Nat.card_prod,run18_blocks_card (by omega : k+l+(n-(k+l)) = n),
    hc,Nat.card_coe_set_eq] at he
  exact he.symm

end Selection

