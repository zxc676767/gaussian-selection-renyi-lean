import Run18PolyFinal
import Run18PolySeries
import Run18SharpTransfer

/-! An explicit test in the window with the first three terms fixed,
together with its consequence for simultaneous depth and count bounds. -/
noncomputable section
open Real Set
namespace Selection

variable {a b C : ℝ} {n : ℕ} [NeZero n]

def poly18Base (b : ℝ) := π/(8*b^2) + 1/b - log b

theorem poly18_screen (ha : 1 < a) (hs : a ≤ 1.23)
    (hn : poly18Base (a-1) + poly18Constant + 4.5*(a-1) ≤ log n) :
    ∀ h ∈ Ioo 0 (log n), Peak18Exact n a h := by
  have hb := sub_pos.mpr ha
  have hr := poly18_positive hb
  have he : 0 < rankElementary (poly18Radius (a-1)) := by unfold rankElementary; positivity
  apply poly18_joint_test ha hs
  apply (log_lt_log_iff he (Nat.cast_pos.mpr (NeZero.pos n))).mp
  rw [poly18_expansion hb]
  unfold poly18Main
  unfold poly18Base at hn
  linarith only [hn,(poly18_error hb (by linarith only [hs])).2]

theorem poly18_window (hb : 0 < b)
    (hs : b ≤ min 0.23 ((C-poly18Constant)/4.5))
    (hn : poly18Base b + C ≤ log n) :
    ∀ h ∈ Ioo 0 (log n), Peak18Exact n (1+b) h := by
  obtain ⟨hu,hv⟩ := le_min_iff.mp hs
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4.5)] at hv
  apply poly18_screen (by linarith only [hb]) (by linarith only [hu])
  rw [show 1+b-1 = b by ring]
  linarith only [hn,hv]

/-- Allow the large-order and small-order tests to alternate arbitrarily. -/
theorem poly18_sequence {A : ℕ → ℝ} {N : ℕ} (ha : ∀ m : ℕ, 0 < m → 1 < A m)
    (ht : ∀ m > N, 0.92 ≤ (A m-1)^2 * log m ∨
      (A m ≤ 1.23 ∧ poly18Base (A m-1) + poly18Constant + 4.5*(A m-1) ≤ log m)) :
    Sharp18Tail N A := by
  refine ⟨ha,?_⟩
  intro m inst hm
  have h := ha m (NeZero.pos m)
  rcases ht m hm with h1|⟨h1,h2⟩
  · exact poly18_all h h1
  exact poly18_screen h h1 h2

end Selection
