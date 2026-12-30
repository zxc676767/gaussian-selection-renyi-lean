import Rank8Global
import Rank8Copy
import Rank8Width

noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
namespace Selection
variable {n m : ℕ} {p : Fin n → ℝ} {q : Fin m → ℝ} {α h : ℝ}

variable [NeZero n] [NeZero m]

theorem rank_feasible (ha : 1 < α) (hh : 0 ≤ h) (hn : rankDim α h ≤ n) :
    ∃ p : Fin n → ℝ, Law p ∧ entropy α p = h := by
  have hl := (le_max_left _ _).trans (show max ⌈Real.exp h⌉₊ (1 + rankN (rankR (α-1))) ≤ n from hn)
  have he : Real.exp h ≤ n := Nat.ceil_le.mp hl
  exact (entropy_attainable_iff (NeZero.pos n) ha h).mpr
    ⟨hh,(Real.le_log_iff_exp_le (Nat.cast_pos.mpr (NeZero.pos n))).mpr he⟩

theorem rank_best (ha : 1 < α) (hh : 0 ≤ h) (hn : rankDim α h ≤ n) :
    ∃ p : Fin n → ℝ, Law p ∧ entropy α p = h ∧
      IsMinOn gaussianWidth {x | Law x ∧ entropy α x = h} p := by
  have hf := (entropy_attainable_iff (NeZero.pos n) ha h).mp (rank_feasible ha hh hn)
  obtain ⟨p,_,hp,he,_,_,hb⟩ := gaussianWidth_extrema ha hf
  exact ⟨p,hp,he,isMinOn_iff.mpr fun x hx => (hb x hx.1 hx.2).1⟩

theorem rank_compare (ha : 1 < α)
    (hm : IsMinOn gaussianWidth {x | Law x ∧ entropy α x = h} p)
    (hq : Law q) (hf : entropy α q = h)
    (hl : IsMinOn gaussianWidth {x | Law x ∧ entropy α x = h} q)
    (hn : rankDim α h ≤ n) : gaussianWidth p ≤ gaussianWidth q := by
  obtain ⟨u,hu,heq⟩ := rank_copy hq ((rank_min_size ha hq hf hl).trans hn)
  exact (isMinOn_iff.mp hm u ⟨hu,(heq.entropy_eq hq hu ha).symm.trans hf⟩).trans_eq
    (heq.width_eq hq hu).symm

theorem rank_stabilization (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hmin : IsMinOn gaussianWidth {x | Law x ∧ entropy α x = h} p)
    (hn : rankDim α h ≤ n) (hm : rankDim α h ≤ m) :
    ∃ q : Fin m → ℝ, Law q ∧ entropy α q = h ∧ SameMasses p q ∧
      gaussianWidth p = gaussianWidth q ∧
      IsMinOn gaussianWidth {x | Law x ∧ entropy α x = h} q := by
  obtain ⟨q,hq,ht⟩ := rank_copy hp ((rank_min_size ha hp he hmin).trans hm)
  have hw := ht.width_eq hp hq
  refine ⟨q,hq,(ht.entropy_eq hp hq ha).symm.trans he,ht,hw,?_⟩
  obtain ⟨u,hu,hf,hl⟩ := rank_best ha ((entropy_nonneg hp ha).trans_eq he) hm
  have hb := rank_compare ha hmin hu hf hl hn
  exact isMinOn_iff.mpr fun x hx => (hw.symm.trans_le hb).trans (isMinOn_iff.mp hl x hx)

end Selection
