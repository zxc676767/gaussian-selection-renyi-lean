import Upper17Sweep

noncomputable section
open Real Set
namespace Selection

/-- Half-open bins only require one unit of separation per mesh,
because internal boundaries belong to the bin on their right. -/
def upper17BinLimit (n : ℕ) (α h : ℝ) := ⌈1/(2*upper17Length n α h)⌉₊

variable {n d : ℕ} [NeZero n] {α h : ℝ}

/-- Exact relationship between the two input-only stopping bounds.
This is not a comparison of the possibly earlier first successful layers. -/
theorem upper17_cut_iff (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    upper17BinLimit n α h ≤ d ↔ upper17Layer n α h ≤ 2*d := by
  have hl := upper17_length_pos ha hh
  rw [upper17BinLimit,upper17Layer,Nat.ceil_le,Nat.ceil_le,div_le_iff₀ (by positivity),
    div_le_iff₀ hl,Nat.cast_mul,Nat.cast_ofNat]
  rw [show (d:ℝ)*(2*upper17Length n α h) = 2*d*upper17Length n α h by ring]

theorem upper17_half_layer (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    upper17BinLimit n α h = (upper17Layer n α h+1)/2 := by
  have h₁ := (upper17_cut_iff (d := upper17BinLimit n α h) ha hh).mp le_rfl
  have h₂ := (upper17_cut_iff (d := (upper17Layer n α h+1)/2) ha hh).mpr (by omega)
  omega

theorem upper17_cut_pos (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    0 < upper17BinLimit n α h :=
  Nat.ceil_pos.mpr (one_div_pos.mpr (mul_pos (by norm_num) (upper17_length_pos ha hh)))

theorem upper17_disjoint (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hd : upper17BinLimit n α h ≤ d) :
    upper17All n α h d = {p : Fin n → ℝ | Orbit11Opt true α h p} := by
  have hp := lt_of_lt_of_le (upper17_cut_pos ha hh) hd
  have hs : 1/(d:ℝ) ≤ upper17Gap n α h := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hp),mul_comm]
    rw [upper17BinLimit,upper17_length ha hh,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Nat.ceil_le,div_le_iff₀ (upper17_positive ha hh)] at hd
    exact hd
  apply Set.Subset.antisymm (fun _ hp' => upper17_sound ha hh hp')
  intro p hw
  obtain ⟨k,l,hr,H,u,hu,he,σ,rfl⟩ := (fill15_upper ha hh).mp hw
  obtain ⟨j,hj,ho,ht⟩ := upper17_pick_exists ha hh hr hu he hp
  let v := upper17Pick n k l α h d j
  have hq : orbit11Point α h v H ∈ upper17Net n α h d :=
    Finset.mem_image.mpr ⟨((k,l),j),upper17_bins_mem.mpr ⟨hr,hj,ho⟩,upper17_bin_point H⟩
  refine ⟨_,hq,σ,?_⟩
  by_cases hl : l = 0
  · subst l
    rw [upper17_empty H α h u v]
  obtain ⟨_,hv,hw'⟩ := upper17_pick_ok ha hh hr hj ho
  have huv : v = u := by
    by_contra hne
    exact ht.not_le (hs.trans (upper17_gap_le hr ⟨Nat.pos_of_ne_zero hl,hv,hw'⟩
      ⟨Nat.pos_of_ne_zero hl,hu,he⟩ hne))
  rw [huv]

end Selection
