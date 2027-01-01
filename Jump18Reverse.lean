import Jump18Band

/-! Dimension reduction of both the ordinary and forced reversal
problems. The finite test uses the area of a band of two envelopes. -/
noncomputable section
open Real Set
namespace Selection

def Jump18Reversal (strict : Bool) (n : ℕ) [NeZero n] (α : ℝ) : Prop :=
  ∃ x ∈ Icc 0 (log n), ∃ y ∈ Icc 0 (log n), x < y ∧ List12RawPair strict n α x y

def Jump18Test (strict : Bool) (n : ℕ) [NeZero n] (α : ℝ) :=
  ∃ j ∈ Finset.range n, j+2 < n ∧
    0 < orbit12Band strict (orbit12Diagram n (j+2)) (orbit11UniformWidth (j+2)) α

variable {n d : ℕ} [NeZero n] [NeZero d] {a α : ℝ}

theorem jump18_test (strict : Bool) (ha : 1 < α) :
    Jump18Reversal strict n α ↔ Jump18Test strict n α := by
  rw [Jump18Reversal,list12_raw_reversal strict ha]
  constructor
  · rintro ⟨j,hj,h⟩
    exact ⟨j,Finset.mem_range.mpr (by omega),hj,h⟩
  rintro ⟨j,_,hj,h⟩
  exact ⟨j,hj,h⟩

theorem jump18_reduce (strict : Bool) (ha : 1 < a) (hh : a ≤ α)
    (hc : cut18Dim a ≤ d) (hd : d ≤ n) :
    Jump18Reversal strict n α ↔ Jump18Reversal strict d α := by
  simp only [Jump18Reversal,list12_raw_reversal strict (ha.trans_le hh)]
  constructor
  · rintro ⟨j,hj,h⟩
    exact ⟨j,(jump18_band strict ha hh hc hd hj).mp h⟩
  rintro ⟨j,hj,h⟩
  exact ⟨j,hj.trans_le hd,(jump18_band strict ha hh hc hd (hj.trans_le hd)).mpr ⟨hj,h⟩⟩

open scoped Classical in
def jump18Search (strict : Bool) (a α : ℝ) :=
  (Finset.range (cut18Dim a)).filter (fun i => Jump18Test strict (i+1) α)

theorem jump18_search_iff (strict : Bool) (ha : 1 < a) (hh : a ≤ α) (i : ℕ) :
    i ∈ jump18Search strict a α ↔ i+1 ≤ cut18Dim a ∧ Jump18Reversal strict (i+1) α := by
  classical
  rw [jump18Search,Finset.mem_filter,Finset.mem_range,jump18_test strict (ha.trans_le hh)]
  rfl

theorem jump18_witness (strict : Bool) (ha : 1 < a) (hh : a ≤ α)
    (hr : Jump18Reversal strict n α) :
    ∃ i ∈ jump18Search strict a α, i+1 ≤ n := by
  let d := cut18Dim a
  have hd : 0 < d := cut18_dim_pos _
  have hn := NeZero.pos n
  rcases le_total n d with h|h
  · have he : n-1+1 = n := by omega
    refine ⟨n-1,(jump18_search_iff strict ha hh _).mpr ⟨by omega,?_⟩,he.le⟩
    simpa only [he] using hr
  letI : NeZero d := ⟨hd.ne'⟩
  have he : d-1+1 = d := by omega
  have hb := (jump18_reduce strict ha hh (le_refl d) h).mp hr
  refine ⟨d-1,(jump18_search_iff strict ha hh _).mpr ⟨by omega,?_⟩,he.le.trans h⟩
  simpa only [he] using hb

end Selection

