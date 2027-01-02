import Run18PivotRowsResult
import Orbit11Exception

/-! The support sizes of all optimizers are obtained by a bounded integer loop, including ties and both entropy endpoints. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def pivotrows18Keys (upper : Bool) (n : ℕ) (α h : ℝ) :=
  (newtonrows18Keys n).filter fun b => 0 < pivotrows18Count upper n b.1 b.2.1 b.2.2 α h

def pivotrows18Support (upper : Bool) (n : ℕ) (α h : ℝ) :=
  (pivotrows18Keys upper n α h).image fun b => b.1+b.2.1+b.2.2

variable [NeZero n]

theorem pivotrows18_support (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) (upper : Bool) (r : ℕ) :
    r ∈ pivotrows18Support upper n α h ↔
      ∃ p : Fin n → ℝ, Orbit11Opt upper α h p ∧ (positiveSupport p).card = r := by
  rw [pivotrows18Support,Finset.mem_image]
  constructor
  · rintro ⟨⟨k,l,m⟩,hb,rfl⟩
    obtain ⟨p,hp,hq⟩ := (pivotrows18_result ha hh upper k l m).mp (Finset.mem_filter.mp hb).2
    exact ⟨p,hp,hq.size⟩
  rintro ⟨p,hp,rfl⟩
  obtain ⟨k,l,m,hs,u,_,hq,_⟩ := rootclass18_cover ha hh hp
  refine ⟨(k,l,m),Finset.mem_filter.mpr ⟨?_,?_⟩,hq.size.symm⟩
  · exact newtonrows18_key (n := n) ⟨k,l,m,u,hs.1⟩
  exact (pivotrows18_result ha hh upper k l m).mpr ⟨p,hp,hq⟩

theorem pivotrows18_eq (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) (upper : Bool) :
    (pivotrows18Support upper n α h : Set ℕ) = Orbit11Supports upper n α h := by
  ext r
  rw [Finset.mem_coe,pivotrows18_support ha hh,orbit11_supports_iff ha]

end Selection
