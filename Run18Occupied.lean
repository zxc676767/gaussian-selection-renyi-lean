import Run18Fast

/-! Occupied-bin counts alone recover the size of the deduplicated layer.
The counting formula does not ask for the selected real coordinate in a bin. -/
noncomputable section
open Real Set
open scoped Classical
namespace Selection

variable {n k l i j d : ℕ} {a h u : ℝ}

def run18Bins (n k l : ℕ) (a h : ℝ) (d : ℕ) :=
  (Finset.range d).filter (fun j => Upper17Occupied n k l a h d j)

def run18Weight (n k l : ℕ) (a h : ℝ) (d : ℕ) :=
  let c := (run18Bins n k l a h d).card
  if l = 0 then min 1 c else c

def run18Tally (n : ℕ) (a h : ℝ) (d : ℕ) :=
  ∑ r ∈ fill15UpperRows n h, n.choose r.1 * (n-r.1).choose r.2 *
    run18Weight n r.1 r.2 a h d

theorem run18_bin_unique (hd : 0 < d)
    (hi : u ∈ Ico (upper17L d i) (upper17R d i))
    (hj : u ∈ Ico (upper17L d j) (upper17R d j)) : i = j := by
  have hd' := (Nat.cast_pos.mpr hd : (0:ℝ) < d)
  have hij := (div_lt_div_iff_of_pos_right hd').mp
    (show (i:ℝ)/d < ((j:ℝ)+1)/d from hi.1.trans_lt hj.2)
  have hji := (div_lt_div_iff_of_pos_right hd').mp
    (show (j:ℝ)/d < ((i:ℝ)+1)/d from hj.1.trans_lt hi.2)
  have hi' : i < j+1 := by exact_mod_cast hij
  have hj' : j < i+1 := by exact_mod_cast hji
  omega

variable [NeZero n]

theorem run18_weight (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hr : (k,l) ∈ fill15UpperRows n h) (d : ℕ) :
    run18Weight n k l a h d = (run18Hits n k l a h d).card := by
  let s := run18Bins n k l a h d
  let f := fun j => run18Normalize l (upper17Pick n k l a h d j)
  change (if l = 0 then min 1 s.card else s.card) = (s.image f).card
  by_cases hl : l = 0
  · rw [if_pos hl]
    rcases s.eq_empty_or_nonempty with he|he
    · rw [he];simp
    have hset : s.image f = {(1:ℝ)/2} := by
      ext x
      rw [Finset.mem_image,Finset.mem_singleton]
      constructor
      · rintro ⟨j,_,rfl⟩
        simp [f,run18Normalize,hl]
      intro hx
      obtain ⟨j,hj⟩ := he
      exact ⟨j,hj,by simp [f,run18Normalize,hl,hx]⟩
    rw [hset,Finset.card_singleton,min_eq_left (Finset.card_pos.mpr he)]
  rw [if_neg hl]
  symm
  apply Finset.card_image_of_injOn
  intro i hi j hj he
  obtain ⟨hi',oi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj',oj⟩ := Finset.mem_filter.mp hj
  have hdi := Finset.mem_range.mp hi'
  have h₁ := (upper17_pick_ok ha hh hr hdi oi).1
  have h₂ := (upper17_pick_ok ha hh hr (Finset.mem_range.mp hj') oj).1
  simp only [f,run18Normalize,if_neg hl] at he
  rw [he] at h₁
  exact run18_bin_unique ((Nat.zero_le i).trans_lt hdi) h₁ h₂

theorem run18_tally (ha : 1 < a) (hh : h ∈ Ioo 0 (log n)) (d : ℕ) :
    run18Tally n a h d = upper17Size n a h d := by
  rw [← run18_size_eq ha hh,run18Tally,run18Size]
  apply Finset.sum_congr rfl
  rintro ⟨k,l⟩ hr
  exact congrArg (fun t => n.choose k * (n-k).choose l * t) (run18_weight ha hh hr d)

end Selection

