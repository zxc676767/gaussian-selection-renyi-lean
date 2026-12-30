import Sharp10Local
import Sharp10Error

/-! A fixed finite test. Geometric spacing avoids excessive work
near the double zero. The outer negative interval uses equal steps. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}

open SharpGap

def sharp10Right (i : ℕ) : ℝ := 0.0003 * (11/10:ℝ)^i
def sharp10Left (i : ℕ) : ℝ := -(0.0003 * (27/25:ℝ)^i)
def sharp10Far (i : ℕ) : ℝ := -0.3 - 41*(i:ℝ)/1800

def Sharp10Grid : Prop :=
  (∀ i : Fin 94, Sharp10Edge (sharp10Right i) (sharp10Right (i.val+1))) ∧
  (∀ i : Fin 90, Sharp10Edge (sharp10Left (i.val+1)) (sharp10Left i)) ∧
  (∀ i : Fin 90, Sharp10Edge (sharp10Far (i.val+1)) (sharp10Far i))

theorem sharp10_asc (f : ℕ → ℝ) (m : ℕ) (h : ∀ i : Fin m, Sharp10Edge (f i) (f (i.val+1)))
    (ht : f 0 ≤ x) (hl : x ≤ f m) : 0 ≤ sharp10F x ∨ m = 0 := by
  induction m with
  | zero => exact Or.inr rfl
  | succ n ih =>
    have h1 := sharp10_edge (h ⟨n,Nat.lt_succ_self n⟩)
    left
    rcases le_or_gt (f n) x with hn|hn
    · exact h1 x ⟨hn,hl⟩
    rcases ih (fun i => h i.castSucc) hn.le with hs|rfl
    · exact hs
    exact (not_lt_of_ge ht hn).elim

theorem sharp10_desc (f : ℕ → ℝ) (m : ℕ) (h : ∀ i : Fin m, Sharp10Edge (f (i.val+1)) (f i))
    (ht : x ≤ f 0) (hl : f m ≤ x) : 0 ≤ sharp10F x ∨ m = 0 := by
  induction m with
  | zero => exact Or.inr rfl
  | succ n ih =>
    have h1 := sharp10_edge (h ⟨n,Nat.lt_succ_self n⟩)
    left
    rcases le_or_gt x (f n) with hn|hn
    · exact h1 x ⟨hl,hn⟩
    rcases ih (fun i => h i.castSucc) hn.le with hs|rfl
    · exact hs
    exact (not_lt_of_ge ht hn).elim

theorem sharp10_cover (hg : Sharp10Grid) (ht : x ∈ Icc (-2.35:ℝ) (32/15)) :
    0 ≤ sharp10F x := by
  rcases le_or_gt |x| 0.0003 with h|h
  · exact sharp10F_local h
  rcases lt_or_ge x 0 with hx|hx
  · rw [abs_of_neg hx] at h
    rcases le_or_gt x (-0.3) with hx'|hx'
    · have h0 : x ≤ sharp10Far 0 := by simpa [sharp10Far] using hx'
      have h1 : sharp10Far 90 ≤ x := by
        apply le_trans _ ht.1
        norm_num [sharp10Far]
      exact (sharp10_desc _ _ hg.2.2 h0 h1).resolve_right (by decide)
    have h0 : x ≤ sharp10Left 0 := by
      norm_num [sharp10Left]
      linarith only [h]
    have h1 : sharp10Left 90 ≤ x := by
      apply le_trans _ hx'.le
      norm_num [sharp10Left]
    exact (sharp10_desc _ _ hg.2.1 h0 h1).resolve_right (by decide)
  rw [abs_of_nonneg hx] at h
  have h0 : sharp10Right 0 ≤ x := by simpa [sharp10Right] using h.le
  have h1 : x ≤ sharp10Right 94 := by
    apply le_trans ht.2
    norm_num [sharp10Right]
  exact (sharp10_asc _ _ hg.1 h0 h1).resolve_right (by decide)

theorem sharp10_grid_center (hg : Sharp10Grid) : Sharp9Center :=
  fun _ ht => sharp10_cover hg (Ioo_subset_Icc_self ht)

theorem sharp10_grid_rank (hg : Sharp10Grid) : RankThree triadOrder :=
  sharp9_center_rank (sharp10_grid_center hg)

theorem sharp10_grid_iff (hg : Sharp10Grid) (ha : 1 < α) : RankThree α ↔ triadOrder ≤ α :=
  sharp9_center_iff (sharp10_grid_center hg) ha

end Selection
