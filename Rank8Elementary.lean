import Rank8Expectation
import Rank8Min
import Rank8Max
import Rank8Stable
import LocalCutArea

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Finset
namespace Selection
variable {n : ℕ} {α β h : ℝ} {p : Fin n → ℝ}

theorem rank_jensen (hn : 0 < n) :
    2/√(2*π) ≤ rankMean n := by
  let i : Fin n := ⟨0,hn⟩
  let f := supportMax (nearUniform_law hn) 0
  let μ := gaussianSpace n
  have he : (∫ x, millsL (f x) ∂μ) = rankMean n := (rank_expectation hn).symm
  have hi : Integrable (fun x => millsL (f x)) μ := by
    by_contra h
    exact (rankMean_pos hn).ne ((integral_undef h).symm.trans he)
  have hx : Integrable (fun x => x i) μ := (canonical_scores n).1 i
  have hp (x : Fin n → ℝ) : millsL 0 + millsV 0 * x i ≤ millsL (f x) := by
    have hl : x i ≤ f x := by
      simpa only [f,supportMax,Pi.zero_apply,add_zero] using
        (Finset.le_sup' (fun j => x j + (0 : Fin n → ℝ) j)
          (mem_positiveSupport.mpr (nearUniform_pos hn i)))
    linarith only [localCut_L_tangent 0 (x i),millsL_strict.monotone hl]
  have hl := integral_mono ((integrable_const (millsL 0)).add (hx.const_mul (millsV 0))) hi hp
  have hx' : (∫ x, x i ∂μ) = 0 := (canonical_scores n).2.1 i
  simp only [Pi.add_apply] at hl
  rw [integral_add (integrable_const _) (hx.const_mul _),integral_mul_left,hx',he] at hl
  simpa [millsL,long_omega_zero,μ] using hl

def rankElementary (x : ℝ) := x*√(2*π)*exp (x^2/2)
def rankTail (β : ℝ) := rankR β + √(2*π)/(2*β)

theorem rank_index_bound {x y : ℝ} (hy : 0 ≤ y) (hx : x ≤ y) :
    (rankN x : ℝ) ≤ rankElementary y := by
  rcases rankN_exact x with hz|⟨hn,hm⟩
  · rw [hz,Nat.cast_zero]
    unfold rankElementary
    positivity
  have hu : gaussianM (nearUniform (rankN x)) 0 (-0) ≤ y := by
    simpa [rankMean] using hm.trans hx
  have hs : (univ : Finset (Fin (rankN x))) ⊆ positiveSupport (nearUniform (rankN x)) :=
    fun i _ => mem_positiveSupport.mpr (nearUniform_pos hn i)
  simpa [rankElementary] using compact_label_bound (nearUniform_law hn) hu hs (by simp)

theorem rank_tail_bound (hb : 0 < β) : rankU β ≤ rankTail β := by
  unfold rankU rankTail
  apply add_le_add_left
  rw [div_le_div_iff₀ (mul_pos hb (rankMean_pos (show 0 < 1 by decide))) (by positivity)]
  have h := (div_le_iff₀ (show 0 < √(2*π) by positivity)).mp
    (rank_jensen (show 0 < 1 by decide))
  linarith only [mul_le_mul_of_nonneg_left h hb.le]

theorem rank_elementary_Q (ha : 1 < α)
    (hn : rankElementary (rankTail (α-1)) < n) : rankQRange n α := by
  have hb := sub_pos.mpr ha
  have ht : 0 ≤ rankTail (α-1) := by unfold rankTail rankR; positivity
  have hw := (rank_index_bound ht (rank_tail_bound hb)).trans_lt hn
  exact Or.inr (Or.inr (by exact_mod_cast hw))

end Selection
