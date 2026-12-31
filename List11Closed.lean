import List11Next
import List11Exception
import Sweep11Closed

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open SharpGap
variable {n r d : ℕ} [NeZero n] [NeZero d] {p : Fin n → ℝ} {α h : ℝ}

theorem gaussian_list11_few (ha : 1 < α) : List11Dichotomy n α h := by
  intro p ho
  rcases le_or_gt (positiveMasses p).card 2 with h2|h3
  · exact Or.inl h2
  have hl : IsLocalMinOn gaussianWidth (full10Face α h p) p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp ho.2.2 q ⟨hq.1,hq.2.1⟩
  exact Or.inr (gaussian_sweep11_local ha ho.1 ho.2.1 hl h3).2.2.2.2.2.1

theorem gaussian_list11_test (ha : 1 < α) :
    Orbit11Opt false α h p ↔ Law p ∧ entropy α p = h ∧ List11Below n α h (gaussianWidth p) :=
  list11_test ha (gaussian_list11_few ha)

theorem gaussian_list11_support (ha : 1 < α) :
    r ∈ Orbit11Supports false n α h ↔
      (∃ q ∈ reg8List n α h, (positiveSupport q).card = r ∧
        List11Below n α h (gaussianWidth q)) ∨
      (r = 3 ∧ 3 ≤ n ∧ h ∈ Icc 0 (log 3) ∧
        3 ∈ Orbit11Supports false 3 α h ∧ List11Below n α h (orbit11Answer false 3 α h)) :=
  list11_support ha (gaussian_list11_few ha)

theorem gaussian_list11_prefix (ha : 1 < α) (hl : 3 ≤ d) (hu : d ≤ n)
    (hex : Orbit11Exception n α h) : Orbit11Exception d α h :=
  list11_prefix ha (gaussian_list11_few ha) hl hu hex

theorem gaussian_list11_exception (ha : 1 < α) :
    Orbit11Exception n α h ↔ 3 ≤ n ∧ Orbit11Exception 3 α h ∧
      orbit11Answer false n α h = orbit11Answer false 3 α h :=
  list11_exception ha (gaussian_list11_few ha)

/-- One new comparison propagates all winning support sizes, including ties. -/
theorem gaussian_list11_next (hn : 3 ≤ n) (ha : 1 < α) (hh : 0 < h) (hu : h ≤ log n) :
    ∃ q ∈ fullList (n+1) α h, TwoPattern q 1 n ∧
      orbit11Answer false (n+1) α h =
        min (orbit11Answer false n α h) (gaussianWidth q) ∧
      ∀ r, r ∈ Orbit11Supports false (n+1) α h ↔
        (r ∈ Orbit11Supports false n α h ∧ orbit11Answer false n α h ≤ gaussianWidth q) ∨
        (r = n+1 ∧ gaussianWidth q ≤ orbit11Answer false n α h) := by
  have hu' : h < log (↑(n+1:ℕ)) := hu.trans_lt
    (log_lt_log (Nat.cast_pos.mpr (NeZero.pos n)) (by exact_mod_cast Nat.lt_succ_self n))
  obtain ⟨q,⟨hq,hQ⟩,_⟩ := unique_Q (Nat.succ_pos n) ha hh hu'
  have ht : TwoPattern q 1 n := by simpa using hQ
  have hd : List11Dichotomy (n+1) α h := gaussian_list11_few ha
  exact ⟨q,hq,ht,list11_step hn ha hh hu hd hq ht,fun _ => list11_next hn ha hh hu hd hq ht⟩

end Selection
