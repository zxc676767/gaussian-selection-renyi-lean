import Run18TailBranchPair

/-! A change of the unique winning count inside a two-profile interval forces a genuine tie in its interior. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

theorem tailbr18_cross (hd : 0 < d) (hdn : d ≤ n) (hl : 0 < l) (hln : l ≤ n)
    (hne : d ≠ l) (ha : 1 < a) (hx : 0 < x) (hxy : x < y) (hy : y < log 2)
    (hs : tailflat18Class n a x d) (ht : tailflat18Class n a y l)
    (hz : ∀ h ∈ Icc x y, tailbr18Pair n d l a h) :
    ∃ h ∈ Ioo x y, tailbr18Tie n d l a h := by
  have hi : Icc x y ⊆ Ioo (0:ℝ) (log 2) :=
    fun _ h => ⟨hx.trans_le h.1,h.2.trans_lt hy⟩
  have hf := ((tailbr18_cont hd ha).sub (tailbr18_cont hl ha)).mono hi
  have hr := tailbr18_strict hd hdn hl hln ha ⟨hx,hxy.trans hy⟩ hs hne
  have hu := tailbr18_strict hl hln hd hdn ha ⟨hx.trans hxy,hy⟩ ht hne.symm
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo hxy.le hf
    (show (0:ℝ) ∈ Ioo (tailbr18W d a x - tailbr18W l a x)
      (tailbr18W d a y - tailbr18W l a y) from ⟨sub_neg.mpr hr,sub_pos.mpr hu⟩)
  have hw := Ioo_subset_Icc_self ht
  exact ⟨t,ht,(tailbr18_tie hd hdn hl hln ha (hi hw) (hz t hw)).mpr (sub_eq_zero.mp he)⟩

end Selection
