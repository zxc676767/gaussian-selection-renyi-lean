import Run18Bound
import Run18Occupied

/-! The first exact and the permanently exact stopping layers can
be tested with counts of occupied bins, with no enumeration of labels. -/
noncomputable section
open Real Set
namespace Selection

def run18First (n : ℕ) (a h : ℝ) :=
  let b := upper17BinLimit n a h
  let t := (Finset.Icc 1 b).filter fun d => run18Tally n a h d = run18Tally n a h b
  (insert b t).min' (Finset.insert_nonempty _ _)

def run18Stable (n : ℕ) (a h : ℝ) :=
  let b := upper17BinLimit n a h
  let t := (Finset.Icc 1 b).filter fun d => run18Tally n a h d ≠ run18Tally n a h b
  t.sup id + 1

variable {n d : ℕ} [NeZero n] {a h : ℝ}

theorem run18_stopping (ha : 1 < a) (hh : h ∈ Ioo 0 (log n)) :
    run18First n a h = upper17First n a h ∧
    run18Stable n a h = upper17Stable n a h := by
  have he : run18Tally n a h = upper17Size n a h := funext (run18_tally ha hh)
  simp only [run18First,run18Stable,he,upper17First,upper17Hits,upper17Stable,upper17Misses,
    and_self]

theorem run18_least (ha : 1 < a) (hh : h ∈ Ioo 0 (log n)) :
    IsLeast {d : ℕ | 0 < d ∧ Upper17Complete n a h d} (run18First n a h) ∧
    IsLeast {d : ℕ | 0 < d ∧ ∀ j ≥ d, Upper17Complete n a h j} (run18Stable n a h) := by
  rw [(run18_stopping ha hh).1,(run18_stopping ha hh).2]
  exact ⟨upper17_first_exact ha hh,upper17_stable ha hh⟩

theorem run18_tally_exact (ha : 1 < a) (hh : h ∈ Ioo 0 (log n)) (hc : Upper17Complete n a h d) :
    {p : Fin n → ℝ | Orbit11Opt true a h p}.ncard = run18Tally n a h d := by
  rw [run18_exact ha hh hc,run18_size_eq ha hh,run18_tally ha hh]

theorem run18_first_count (ha : 1 < a) (hh : h ∈ Ioo 0 (log n)) :
    let d := run18First n a h
    {p : Fin n → ℝ | Orbit11Opt true a h p}.ncard = run18Tally n a h d ∧
    {p : Fin n → ℝ | Orbit11Opt true a h p}.ncard ≤ 2^n + 2^(n-1)*n*d := by
  have hc := (run18_least ha hh).1.1.2
  exact ⟨run18_tally_exact ha hh hc,run18_cap ha hh hc⟩

end Selection

