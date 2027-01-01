import List12Finite
import FullSupport

noncomputable section
open Set Real
namespace Selection

/-- Candidate rows for an interior entropy. In (k,l) the omitted
multiplicity is n-(k+l). -/
def fill15UpperRows (n : ℕ) (h : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.Ico 1 ⌈exp h⌉₊ ×ˢ Finset.range 2).filter (fun r => r.1+r.2 < n)

theorem fill15_upper_count (n : ℕ) (h : ℝ) :
    (fill15UpperRows n h).card ≤ (⌈exp h⌉₊-1)*2 := by
  unfold fill15UpperRows
  apply (Finset.card_filter_le _ _).trans
  rw [Finset.card_product,Nat.card_Ico,Finset.card_range]

variable {n k l m : ℕ} {α h u : ℝ} {p : Fin n → ℝ}

theorem fill15_slots (hh : h < log n) :
    Orbit11Strip true n k l m h ∧ k+l+m = n ↔
      (k,l) ∈ fill15UpperRows n h ∧ m = n-(k+l) := by
  simp only [fill15UpperRows,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨_,hk,H⟩,he⟩
    rcases H with ⟨hm,hl,h0⟩|⟨hm,h1,_,hr⟩
    · rw [show n = k by omega] at hh
      exact (hh.ne h0).elim
    have ht := Nat.lt_ceil.mpr ((log_lt_iff_lt_exp (Nat.cast_pos.mpr hk)).mp h1)
    simp only [Orbit11Row,if_true] at hr
    exact ⟨⟨⟨⟨hk,ht⟩,by omega⟩,by omega⟩,by omega⟩
  rintro ⟨⟨⟨⟨hk,ht⟩,hl⟩,hn⟩,hm⟩
  have he : k+l+m = n := by omega
  have h1 := (log_lt_iff_lt_exp (Nat.cast_pos.mpr (show 0 < k from hk))).mpr (Nat.lt_ceil.mp ht)
  refine ⟨⟨he.le,hk,Or.inr ⟨by omega,h1,?_,?_⟩⟩,he⟩
  · rw [←he] at hh
    simpa only [Nat.cast_add] using hh
  simp only [Orbit11Row,if_true]
  omega

variable [NeZero n]

theorem fill15_upper_cover (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    Orbit11Opt true α h p ↔
      ∃ k l, (k,l) ∈ fill15UpperRows n h ∧ ∃ H : k+l+(n-(k+l)) ≤ n,
        ∃ u ∈ Ioo (0:ℝ) 1, orbit11Track k l (n-(k+l)) α h u = orbit11Answer true n α h ∧
          ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h u H ∘ σ := by
  constructor
  · intro ho
    have hf := gaussian_max_full_support ho.1 ha hh.1 ho.2.1 ho.2.2
    have hs : positiveSupport p = Finset.univ := by
      ext i
      simp [mem_positiveSupport,hf i]
    obtain ⟨a,b,c,S,v,hv,hw,σ,he⟩ := (orbit11_opt_iff ha).mp ho
    have ht : (positiveSupport p).card = n := by simp [hs]
    rw [he,orbit11_support_perm,S.size ha hv] at ht
    obtain ⟨hrow,hm⟩ := (fill15_slots hh.2).mp ⟨S,ht⟩
    subst c
    exact ⟨a,b,hrow,S.1,v,hv,hw,σ,he⟩
  rintro ⟨a,b,hrow,_,v,hv,hw,H⟩
  have ht := ((fill15_slots hh.2).mpr ⟨hrow,rfl⟩).1
  exact (orbit11_opt_iff ha).mpr ⟨a,b,_,ht,v,hv,hw,H⟩

end Selection