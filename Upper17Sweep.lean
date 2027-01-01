import Upper17Pick

noncomputable section
open Real Set
namespace Selection

open Classical in
def upper17Bins (n : ℕ) (α h : ℝ) (d : ℕ) :=
  ((fill15UpperRows n h) ×ˢ Finset.range d).filter
    fun t => Upper17Occupied n t.1.1 t.1.2 α h d t.2

def upper17Center (n : ℕ) (α h : ℝ) (d : ℕ) (t : (ℕ × ℕ) × ℕ) : Fin n → ℝ :=
  let k := t.1.1
  let l := t.1.2
  if H : k+l+(n-(k+l)) ≤ n then
    orbit11Point α h (upper17Pick n k l α h d t.2) H
  else 0

open Classical in
def upper17Net (n : ℕ) (α h : ℝ) (d : ℕ) :=
  (upper17Bins n α h d).image (upper17Center n α h d)

def upper17All (n : ℕ) (α h : ℝ) (d : ℕ) : Set (Fin n → ℝ) :=
  {p | ∃ q ∈ upper17Net n α h d, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ}

theorem upper17_net_size (n : ℕ) (α h : ℝ) (d : ℕ) :
    (upper17Net n α h d).card ≤ (⌈exp h⌉₊-1)*2*d := by
  classical
  unfold upper17Net upper17Bins
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  rw [Finset.card_product,Finset.card_range]
  exact Nat.mul_le_mul_right _ (fill15_upper_count n h)

variable {n k l j d : ℕ} {α h : ℝ} {p : Fin n → ℝ}

theorem upper17_bins_mem :
    ((k,l),j) ∈ upper17Bins n α h d ↔
      (k,l) ∈ fill15UpperRows n h ∧ j < d ∧ Upper17Occupied n k l α h d j := by
  simp only [upper17Bins,Finset.mem_filter,Finset.mem_product,Finset.mem_range,and_assoc]

theorem upper17_bin_point (H : k+l+(n-(k+l)) ≤ n) :
    upper17Center n α h d ((k,l),j) =
      orbit11Point α h (upper17Pick n k l α h d j) H := by
  simp only [upper17Center,dif_pos H]

variable [NeZero n]

theorem upper17_sound (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hp : p ∈ upper17All n α h d) : Orbit11Opt true α h p := by
  obtain ⟨q,hq,σ,hp⟩ := hp
  obtain ⟨⟨⟨k,l⟩,j⟩,ht,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hr,hj,ho⟩ := upper17_bins_mem.mp ht
  have H := ((fill15_slots hh.2).mpr ⟨hr,rfl⟩).1.1
  obtain ⟨_,hu,he⟩ := upper17_pick_ok ha hh hr hj ho
  rw [upper17_bin_point H] at hp
  exact (fill15_upper ha hh).mpr ⟨k,l,hr,H,_,hu,he,σ,hp⟩

end Selection
