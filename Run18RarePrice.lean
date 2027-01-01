import Run18RareJoint
import Run18RareErase

noncomputable section
open Real MeasureTheory ProbabilityTheory Set
namespace Selection

variable {n : ℕ} [NeZero n] {i : Fin n} {r : Fin n → Fin n} {b : ℝ}

theorem Rare18Erase.price (s : Rare18Erase i r) (a : Fin n → ℝ)
    (hb : b ∈ Ioo (0:ℝ) 1) :
    b*a i + (1-b)*mix18Mean r a + bin18G b ≤
      ∫ x, bin18Max a x ∂gaussianSpace n := by
  have hy := mix18_top_int r a
  have hx := (canonical_scores n).1 i
  have h := rare18_joint i (rare18_meas r a) hy (s.indep a) hb (-a i)
  have hg : Integrable (fun x => max (x i-mix18Top r a x- -a i) 0) (gaussianSpace n) :=
    ((hx.sub hy).sub (integrable_const _)).pos_part
  have hm : (fun x => max (x i-mix18Top r a x- -a i) 0) ≤
      (fun x => bin18Max a x-mix18Top r a x) := by
    intro x
    refine max_le ?_ (sub_nonneg.mpr ?_)
    · have hh : x i+a i ≤ bin18Max a x := le_topValue (fun j => x j+a j) i
      dsimp only
      linarith only [hh]
    change topValue (fun j => x (r j)+a (r j)) ≤ bin18Max a x
    apply Finset.sup'_le
    exact fun j _ => le_topValue (fun k => x k+a k) (r j)
  have hh : Integrable (fun x => bin18Max a x - mix18Top r a x) (gaussianSpace n) :=
    (bin18_max_int a).sub hy
  have hu := h.trans (integral_mono hg hh hm)
  rw [integral_sub (bin18_max_int a) hy] at hu
  unfold mix18Mean
  linarith only [hu]

end Selection
