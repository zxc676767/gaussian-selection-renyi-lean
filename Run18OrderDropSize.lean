import Run18OrderDropHigh

/-! The largest direct decrease, with a zero default, ranges over all positive increments. It is attained when nonzero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r D : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]

def orderdrop18E (n D : ℕ) := {p : ℕ × ℕ |
  2 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ n ∧ D ≤ p.1 - p.2}

def orderdrop18S (n : ℕ) := {r : ℕ | r = 0 ∨ ∃ b > (0:ℝ), ∃ h ∈ Ioo 0 (log n),
  twinjump18J true n (1+b) h < twinjump18J false n (1+b) h ∧
  r = twinjump18J false n (1+b) h - twinjump18J true n (1+b) h}

def orderdrop18J (n : ℕ) := sSup (orderdrop18S n)

theorem orderdrop18_bound (hr : r ∈ orderdrop18S n) : r ≤ n-2 := by
  rcases hr with rfl|⟨b,hb,h,hh,_,rfl⟩
  · exact Nat.zero_le _
  have ha := lt_add_of_pos_right 1 hb
  have hl := (twinjump18_index ha hh false).2.1
  have hu := (twinjump18_index ha hh true).1
  omega

theorem orderdrop18_greatest (n : ℕ) [NeZero n] :
    IsGreatest (orderdrop18S n) (orderdrop18J n) := by
  have h : BddAbove (orderdrop18S n) := ⟨n-2,fun _ he => orderdrop18_bound he⟩
  exact ⟨Nat.sSup_mem ⟨0,Or.inl rfl⟩ h,fun _ hr => le_csSup h hr⟩

theorem orderdrop18_witness (hd : 0 < D) :
    D ≤ orderdrop18J n ↔
      ∃ b ∈ Ioc 0 orderdrop18B, OrderHit18Transition n (orderdrop18E n D) b := by
  have hg := orderdrop18_greatest n
  constructor
  · intro hD
    rcases hg.1 with hz|⟨b,hb,h,hh,hj,he⟩
    · exact False.elim (not_le_of_gt hd (hD.trans_eq hz))
    have ha := lt_add_of_pos_right 1 hb
    have ht : b < orderdrop18B := lt_of_not_ge (fun ht => not_le_of_gt hj (orderdrop18_high ht hh))
    exact ⟨b,⟨hb,ht.le⟩,h,⟨hh,hj.ne'⟩,(twinjump18_index ha hh true).1,hj,
      (twinjump18_index ha hh false).2.1,hD.trans_eq he⟩
  rintro ⟨b,hb,h,⟨hh,_⟩,_,hj,_,he⟩
  exact he.trans (hg.2 (Or.inr ⟨b,hb.1,h,hh,hj,rfl⟩))

end Selection
