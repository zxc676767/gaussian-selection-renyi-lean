import Triad11Edge
import Triad11Join

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {x : ℝ}

theorem triad11_asc_floor (f : ℕ → ℝ) (m : ℕ) (h : ∀ i : Fin m, Triad11Edge (f i) (f (i.val+1)))
    (ht : f 0 ≤ x) (hl : x ≤ f m) : Triad11Floor x ∨ m = 0 := by
  induction m with
  | zero => exact Or.inr rfl
  | succ n ih =>
    have h1 := triad11_edge_floor (h ⟨n,Nat.lt_succ_self n⟩)
    left
    rcases le_or_gt (f n) x with hn|hn
    · exact h1 x ⟨hn,hl⟩
    rcases ih (fun i => h i.castSucc) hn.le with hs|rfl
    · exact hs
    exact (not_lt_of_ge ht hn).elim

theorem triad11_desc_floor (f : ℕ → ℝ) (m : ℕ) (h : ∀ i : Fin m, Triad11Edge (f (i.val+1)) (f i))
    (ht : x ≤ f 0) (hl : f m ≤ x) : Triad11Floor x ∨ m = 0 := by
  induction m with
  | zero => exact Or.inr rfl
  | succ n ih =>
    have h1 := triad11_edge_floor (h ⟨n,Nat.lt_succ_self n⟩)
    left
    rcases le_or_gt x (f n) with hn|hn
    · exact h1 x ⟨hl,hn⟩
    rcases ih (fun i => h i.castSucc) hn.le with hs|rfl
    · exact hs
    exact (not_lt_of_ge ht hn).elim

def Triad11Reduced : Prop :=
  (∀ i : Fin 65, Triad11Check (sharp10Ri (i.val+29)) (sharp10Ri (i.val+30))) ∧
  (∀ i : Fin 54, Triad11Check (sharp10Li (i.val+37)) (sharp10Li (i.val+36))) ∧
  (∀ i : Fin 90, Triad11Check (sharp10Ti (i.val+1)) (sharp10Ti i))

theorem triad11_reduced_floor (hc : Triad11Reduced) (ht : x ∈ Icc (-2.35:ℝ) (32/15))
    (h : 0.005 < |x|) : Triad11Floor x := by
  rcases lt_or_ge x 0 with hx|hx
  · rw [abs_of_neg hx] at h
    rcases le_or_gt x (-0.3) with hx'|hx'
    · have h0 : x ≤ sharp10Far 0 := by simpa [sharp10Far] using hx'
      have h1 : sharp10Far 90 ≤ x := by
        apply le_trans _ ht.1
        norm_num [sharp10Far]
      have he (i : Fin 90) := triad11_check (sharp10_Ti _) (sharp10_Ti _) (hc.2.2 i)
      exact (triad11_desc_floor sharp10Far 90 he h0 h1).resolve_right (by decide)
    have h0 : x ≤ sharp10Left 36 := by
      apply le_trans (show x ≤ -0.005 by linarith only [h])
      norm_num [sharp10Left]
    have h1 : sharp10Left (54+36) ≤ x := by
      apply le_trans _ hx'.le
      norm_num [sharp10Left]
    have he (i : Fin 54) := triad11_check (sharp10_Li _) (sharp10_Li _) (hc.2.1 i)
    exact (triad11_desc_floor (fun i => sharp10Left (i+36)) 54 he h0 h1).resolve_right (by decide)
  rw [abs_of_nonneg hx] at h
  have h0 : sharp10Right 29 ≤ x := by
    apply le_trans _ h.le
    norm_num [sharp10Right]
  have h1 : x ≤ sharp10Right (65+29) := by
    apply le_trans ht.2
    norm_num [sharp10Right]
  have he (i : Fin 65) := triad11_check (sharp10_Ri _) (sharp10_Ri _) (hc.1 i)
  exact (triad11_asc_floor (fun i => sharp10Right (i+29)) 65 he h0 h1).resolve_right (by decide)

theorem triad11_floor (hm : Sharp10Matched) (ht : x ∈ Icc (-2.35:ℝ) (32/15)) :
    Triad11Floor x := by
  rcases le_or_gt |x| 0.005 with h|h
  · exact triad11_small_floor h
  exact triad11_reduced_floor ⟨triad11_join_R hm,triad11_join_L hm,triad11_join_T hm⟩ ht h

end Selection
