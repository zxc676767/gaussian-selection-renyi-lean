import Quad10Closed
import Full10Main
import Whole10Powers
import Binary10Window

/-! Concluding statements. The quadrature proofs are discharged by the forty
groups and the initial untruncated comparison imported by Quad10Closed. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem theorem209 : Full10Theorem209 := full10_209 quad10_closed

theorem theorem209_ratio {x : ℝ} {S : Set ℝ} (hx : 0 ≤ x) (hs : Full10Ray S)
    (h5 : full10Expect x S millsL ≤ 5) :
    let m := full10Expect x S millsL
    let Q := full10Expect x S millsQ
    let R := full10Expect x S wr9R
    0 < m ∧ R + m*Q - 2*Q^2/m < 0 :=
  full10_209_ratio quad10_closed hx hs h5

theorem theorem21 : Full10Theorem21 := full10_209_implies_21 theorem209

theorem theorem209_uniform :
    ∃ ε > (0:ℝ), ∀ x p, Cap10Law x p → cap10D x p ≤ -ε :=
  slide10_uniform_iff.mp quad10_closed

theorem whole10_powers : Whole10Powers := whole10_all quad10_closed


theorem whole10_two_iff :
    (∀ {m : ℕ} [NeZero m] {q : Fin m → ℝ} {a b : ℝ}, 1 < a → Law q → entropy a q = b →
      IsMinOn gaussianWidth {x | Law x ∧ entropy a x = b} q →
      (positiveMasses q).card ≤ 2) ↔
    (∀ {m : ℕ} [NeZero m] {q w : Fin m → ℝ} {a b : ℝ}, ¬Curve10FinalCase a b q w) :=
  gaussian_curve10_final_iff quad10_closed

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

theorem whole10_mid_two
    (hl : 1.1 ≤ α) (hu : α ≤ 1.25)
    (hp : Law p) (he : entropy α p = h)
    (hn : 4 ≤ (positiveSupport p).card ∨ h ≤ binary10Edge α binary10C ∨ log 3 ≤ h)
    (hm : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport p} p) :
    (positiveMasses p).card ≤ 2 :=
  binary10_ref_mid_two quad10_closed hl hu hp he hn hm

theorem whole10_min_two
    (hl : 1.1 ≤ α) (hu : α ≤ 1.25) (hp : Law p) (he : entropy α p = h)
    (hn : 4 ≤ (positiveSupport p).card ∨ h ≤ binary10Edge α binary10C ∨ log 3 ≤ h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 ∧ Reg8Candidate h p :=
  binary10_ref_min_two quad10_closed hl hu hp he hn hm

theorem whole10_orbit_iff (hl : 1.1 ≤ α) (hupp : α ≤ 1.25)
    (hr : h ≤ binary10Edge α binary10C ∨ log 3 ≤ h)
    (hh : h ∈ Icc 0 (log n)) :
    (Law p ∧ entropy α p = h ∧ IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃ q ∈ reg8List n α h, IsMinOn gaussianWidth (reg8List n α h) q ∧
        ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ :=
  binary10_ref_orbit_iff quad10_closed hl hupp hr hh

end Selection
