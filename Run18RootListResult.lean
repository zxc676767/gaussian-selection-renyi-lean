import Run18RootListTriple
import Orbit11Strip

/-! Test the integer and entropy constraints, then extract a finite list of angles. The resulting index test is equivalent to the original stationary equations. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def rootlist18Row (k l m : ℕ) (α h : ℝ) : Finset ℝ :=
  if l = 0 then {1/2} else
    orbit11Hits (orbit11Residual k l m α h) (rootlist18Depth k l m α h) 0 1

theorem rootlist18_row (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hm : 0 < m) (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    u ∈ rootlist18Row k l m α h ↔ Orbit11Root k l m α h u := by
  rcases Nat.eq_zero_or_pos l with rfl|hl
  · rw [rootlist18Row,if_pos rfl,Finset.mem_singleton]
    refine ⟨?_,fun R => R.pair rfl⟩
    rintro rfl
    exact ⟨⟨hk,hm,by norm_num,by norm_num⟩,lo,hi,fun _ => rfl,fun h => (lt_irrefl _ h).elim⟩
  rw [rootlist18Row,if_neg hl.ne']
  exact (rootlist18_triple ha hr hk hl hm lo hi _).mp le_rfl u

theorem rootlist18_result (ha : 1 < α) (I : Orbit11Index n) :
    I.allowed upper α h ↔ Orbit11Strip upper n I.k I.l I.m h ∧
      I.u ∈ rootlist18Row I.k I.l I.m α h := by
  by_cases hm : I.m = 0
  · rw [Orbit11Index.allowed,if_pos hm]
    constructor
    · rintro ⟨hk,hl,hu,he⟩
      exact ⟨⟨I.bound,hk,Or.inl ⟨hm,hl,he⟩⟩,by simp [rootlist18Row,hl,hu]⟩
    rintro ⟨⟨_,hk,⟨_,hl,he⟩|h'⟩,hu⟩
    · exact ⟨hk,hl,by simpa [rootlist18Row,hl] using hu,he⟩
    exact (h'.1.ne' hm).elim
  rw [Orbit11Index.allowed,if_neg hm]
  constructor
  · rintro ⟨hr,R⟩
    exact ⟨⟨I.bound,R.shape.left,Or.inr ⟨R.shape.right,R.lo,R.hi,hr⟩⟩,
      (rootlist18_row ha hr R.shape.left R.shape.right R.lo R.hi).mpr R⟩
  rintro ⟨⟨_,hk,h'|⟨hm',lo,hi,hr⟩⟩,hu⟩
  · exact (hm h'.1).elim
  exact ⟨hr,(rootlist18_row ha hr hk hm' lo hi).mp hu⟩

end Selection
