import Upper16Cell

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def upper16Center (n : ℕ) (α h : ℝ) (d : ℕ) (t : (ℕ × ℕ) × ℕ) : Fin n → ℝ :=
  let k := t.1.1
  let l := t.1.2
  if H : k+l+(n-(k+l)) ≤ n then
    orbit11Point α h (upper16Pick n k l α h d t.2) H
  else 0

open Classical in
def upper16Net (n : ℕ) (α h : ℝ) (d : ℕ) :=
  (upper16Cells n α h d).image (upper16Center n α h d)

def upper16All (n : ℕ) (α h : ℝ) (d : ℕ) : Set (Fin n → ℝ) :=
  {p | ∃ q ∈ upper16Net n α h d, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ}

theorem upper16_net_card (n : ℕ) (α h : ℝ) (d : ℕ) :
    (upper16Net n α h d).card ≤ (⌈exp h⌉₊-1)*2*d := by
  unfold upper16Net
  exact Finset.card_image_le.trans (upper16_card n α h d)

variable {n k l m d j : ℕ} {α h : ℝ} {p : Fin n → ℝ}

theorem upper16_point (S : Orbit11Strip true n k l m h)
    (ha : 1 < α) (σ : Equiv.Perm (Fin n)) :
    ContinuousOn (fun u => orbit11Point α h u S.1 ∘ σ) (Ioo 0 1) := by
  have hf : ContinuousOn (fun u => orbit11Point α h u S.1) (Ioo 0 1) := by
    rcases S.2.2 with ⟨hm,_⟩|⟨hm,lo,hi,_⟩
    · simp only [orbit11Point,if_pos hm]
      exact continuousOn_const
    apply (orbit11_law_cont S.2.1 hm ha lo hi S.1).congr
    intro v hv
    have H : Orbit11Shape k l m v := ⟨S.2.1,hm,hv.1,hv.2⟩
    simp only [orbit11Point,if_neg hm.ne',orbit11_direct_eq H ha lo hi,orbit11Law]
  exact continuousOn_pi.mpr fun i => (continuousOn_pi.mp hf) (σ i)

theorem upper16_center_eq (H : k+l+(n-(k+l)) ≤ n) :
    upper16Center n α h d ((k,l),j) =
      orbit11Point α h (upper16Pick n k l α h d j) H := by
  simp only [upper16Center,dif_pos H]

variable [NeZero n]

theorem upper16_exact (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hp : p ∈ upper16All n α h d) : Orbit11Opt true α h p := by
  obtain ⟨q,hq,σ,hp⟩ := hp
  obtain ⟨⟨⟨k,l⟩,j⟩,ht,rfl⟩ := Finset.mem_image.mp hq
  have hr := (upper16_mem.mp ht).1
  have H := ((fill15_slots hh.2).mpr ⟨hr,rfl⟩).1.1
  obtain ⟨_,hu,he⟩ := upper16_sound ha hh ht
  rw [upper16_center_eq H] at hp
  exact (fill15_upper ha hh).mpr ⟨k,l,hr,H,_,hu,he,σ,hp⟩

theorem upper16_compact (ha : 1 < α) (h : ℝ) :
    IsCompact {p : Fin n → ℝ | Orbit11Opt true α h p} := by
  have hc := entropy_fiber_compact n ha h
  have hw := (gaussianWidth_continuous n).mono
    (show {p : Fin n → ℝ | Law p ∧ entropy α p = h} ⊆ {p | Law p} from fun _ e => e.1)
  have hi : {p : Fin n → ℝ | Orbit11Opt true α h p} =
      {p | (Law p ∧ entropy α p = h) ∧ gaussianWidth p = orbit11Answer true n α h} := by
    ext p
    constructor
    · rintro ⟨hp,he,hm⟩
      exact ⟨⟨hp,he⟩,(orbit11_max_answer ha hp he hm).symm⟩
    rintro ⟨⟨hp,he⟩,hw'⟩
    exact ⟨hp,he,isMaxOn_iff.mpr fun q hq =>
      (orbit11_max_bound ha hq.1 hq.2).trans_eq hw'.symm⟩
  rw [hi]
  exact hc.of_isClosed_subset (hc.isClosed.isClosed_eq hw continuousOn_const) (fun _ h => h.1)

end Selection