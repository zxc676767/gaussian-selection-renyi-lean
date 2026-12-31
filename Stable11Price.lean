import Stable11Size
import Stable11Lower

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n k : ℕ} [NeZero n] [NeZero k] {a e α h : ℝ}

def stable11Cut (k : ℕ) [NeZero k] (a e : ℝ) :=
  2*(1+stable11Loss+gaussianWidth (nearUniform k)/stable11Part a e)

def stable11Limit (k : ℕ) [NeZero k] (a e : ℝ) : ℕ :=
  max (max 3 k) (stable11Count (stable11Cut k a e))

theorem stable11_cut_pos (k : ℕ) [NeZero k] (ha : 1 < a) (he : 0 < e) :
    0 < stable11Cut k a e := by
  have ht : 0 ≤ stable11Loss := integral_nonneg (fun _ => abs_nonneg _)
  have hz : 0 ≤ gaussianWidth (nearUniform k) := width_nonneg
    (canonical_scores k).1 (canonical_scores k).2.1 (nearUniform_law (NeZero.pos k))
  unfold stable11Cut
  have hp := stable11_pos ha he
  positivity

omit [NeZero n] in
theorem stable11_price (ha : 1 < a) (hu : a ≤ α) (he : 0 < e) (hl : e ≤ h)
    (hn : stable11Count (stable11Cut k a e) ≤ n+1)
    {p : Fin (n+1) → ℝ} (hp : p ∈ fullList (n+1) α h) (ht : TwoPattern p 1 n) :
    gaussianWidth (nearUniform k) < gaussianWidth p := by
  have hc := stable11_pos ha he
  have hz : 0 ≤ gaussianWidth (nearUniform (n+1)) := width_nonneg
    (canonical_scores (n+1)).1 (canonical_scores (n+1)).2.1 (nearUniform_law (Nat.succ_pos _))
  apply lt_of_lt_of_le _ (stable11_scale (ha.trans_le hu) (he.trans_le hl) hp ht)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (stable11_mono ha hu he hl) hz)
  rw [← div_lt_iff₀' hc]
  apply lt_of_lt_of_le _ (stable11_lower (n+1) (stable11Cut k a e))
  have hd := mul_le_mul_of_nonneg_left (stable11_probability hn) (stable11_cut_pos k ha he).le
  have ht' : stable11Cut k a e =
      2*(1+stable11Loss+gaussianWidth (nearUniform k)/stable11Part a e) := rfl
  linarith only [hd,ht']

theorem stable11_old (ha : 1 < α) (hh : 0 ≤ h) (hu : h ≤ log k) (hn : k ≤ n) :
    orbit11Answer false n α h ≤ gaussianWidth (nearUniform k) := by
  obtain ⟨p,hp⟩ := orbit11_min_achieved (n := k) ha ⟨hh,hu⟩
  exact (orbit11_min_mono ha ⟨hh,hu⟩ hn).trans
    ((orbit11_min_answer ha hp.1 hp.2.1 hp.2.2).trans_le (stable11_cap hp.1))

end Selection
