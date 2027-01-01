import Run18OddsFinal
import Run18OddsBounds
import Run18Ready

/-! Use only comparisons in the elementary order and dimension test.
At a hit the list requires a single scalar integral, with no bin tests. -/
noncomputable section
open Real Set
open scoped Classical
namespace Selection

def Run18Easy (n : ℕ) (a : ℝ) : Prop :=
  (n ≠ 3 ∧ 1.23 ≤ a) ∨ 24/17 ≤ a ∨
    2.01 ≤ (a-1)^2 * log n ∨
    (a ≤ 1.23 ∧ peak18Cost (a-1) ≤ (a-1)^2 * log n) ∨
    rankElementary (peak18Radius (a-1)) < n

def Run18Direct (n : ℕ) (a h : ℝ) : Prop :=
  h ∈ Ioo 0 (log n) ∧ Run18Easy n a

def run18FastList (n : ℕ) (a h : ℝ) :=
  if Run18Direct n a h then Finset.univ.image (full18Law n a h)
  else run18Solver n a h (run18DepthAll n a h)

def run18FastCount (n : ℕ) (a h : ℝ) :=
  if Run18Direct n a h then n else run18Number n a h

def run18FastDepth (n : ℕ) (a h : ℝ) :=
  if Run18Direct n a h then (1,1) else (run18DepthAll n a h,run18Permanent n a h)

variable {n : ℕ} [NeZero n] {a h : ℝ}

theorem run18_direct (ha : 1 < a) (hd : Run18Direct n a h) :
    Peak18Exact n a h := by
  obtain ⟨hh,hr⟩ := hd
  rcases hr with hr|hr|hr|⟨hs,ht⟩|hr
  · exact peak18_exact ha hh (Or.inr (Or.inr hr))
  · exact peak18_exact ha hh (Or.inl (Or.inl hr))
  · exact peak18_all ha hr h hh
  · exact peak18_improved ha hs ht h hh
  exact peak18_joint_test ha hr h hh

theorem run18_fast_roster (ha : 1 < a) :
    (↑(run18FastList n a h) : Set (Fin n → ℝ)) =
      {p : Fin n → ℝ | Orbit11Opt true a h p} ∧
    (run18FastList n a h).card = run18FastCount n a h := by
  have he : (↑(run18FastList n a h) : Set (Fin n → ℝ)) =
      {p : Fin n → ℝ | Orbit11Opt true a h p} := by
    unfold run18FastList
    split_ifs with hd
    · rw [(run18_direct ha hd).2.2.1]
      simp
    exact (run18_all_ready ha).1
  refine ⟨he,?_⟩
  rw [←Set.ncard_coe_Finset,he]
  unfold run18FastCount
  split_ifs with hd
  · exact (run18_direct ha hd).2.2.2.1
  exact run18_number ha

theorem run18_fast_least (ha : 1 < a) :
    IsLeast {d | Run18Ready n a h d} (run18FastDepth n a h).1 ∧
    IsLeast {d | ∀ j ≥ d, Run18Ready n a h j} (run18FastDepth n a h).2 := by
  have he : run18FastDepth n a h = (run18DepthAll n a h,run18Permanent n a h) := by
    unfold run18FastDepth
    split_ifs with hd
    · obtain ⟨h1,h2⟩ := (run18_direct ha hd).2.2.2.2
      rw [run18DepthAll,run18Permanent,if_pos hd.1,if_pos hd.1,h1,h2]
    rfl
  rw [he]
  exact run18_least_all ha

end Selection

