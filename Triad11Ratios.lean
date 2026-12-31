import Triad11Jet

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

theorem triad11_ratio {f g a b F G x y P l r : ℝ} {k : ℕ}
    (hf : 0 < f) (ha : 0 < a) (hx : 0 ≤ x) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hF : F ∈ Icc f g) (hG : G ∈ Icc a b) (hP : P ∈ Icc x y)
    (h1 : l*b^(k+1) ≤ x*f^k) (h2 : y*g^k ≤ r*a^(k+1)) :
    P*F^k/G^(k+1) ∈ Icc l r := by
  have hp := hf.trans_le hF.1
  have hq := ha.trans_le hG.1
  constructor
  · apply (le_div_iff₀ (pow_pos hq _)).mpr
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hG.2 _) hl).trans
      (h1.trans (mul_le_mul hP.1 (pow_le_pow_left₀ hf.le hF.1 _) (pow_pos hf _).le (hx.trans hP.1)))
  apply (div_le_iff₀ (pow_pos hq _)).mpr
  exact (mul_le_mul hP.2 (pow_le_pow_left₀ hp.le hF.2 _) (pow_pos hp _).le
    ((hx.trans hP.1).trans hP.2)).trans (h2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hG.1 _) hr))

def Triad11Moments (J : ℝ → ℝ) (t : ℝ) : Prop :=
  J (-t) ∈ Icc (0.3332833:ℝ) 0.3333834 ∧
  deriv J (-t) ∈ Icc (0.4229921:ℝ) 0.4232922 ∧
  deriv (deriv J) (-t) ∈ Icc (0.4134466:ℝ) 0.4135467 ∧
  triad11J3 J (-t) ∈ Icc (0.2480314:ℝ) 0.2484315 ∧
  -triad11J4 J (-t) ∈ Icc (0.0046:ℝ) 0.0073 ∧
  -triad11J5 J (-t) ∈ Icc (0.092:ℝ) 0.149

theorem Triad11Moments.ratios {J : ℝ → ℝ} {t : ℝ} (h : Triad11Moments J t) :
    triad11Q J t ∈ Icc (0.7690:ℝ) 0.7706 ∧
    triad11R J t ∈ Icc (0.3632:ℝ) 0.3649 ∧
    triad11U J t ∈ Icc (-0.0085:ℝ) (-0.0053) ∧
    triad11V J t ∈ Icc (-0.136:ℝ) (-0.083) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · exact triad11_ratio (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h0 h1 h2 (by norm_num) (by norm_num)
  · exact triad11_ratio (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h0 h1 h3 (by norm_num) (by norm_num)
  · have hm := triad11_ratio (k := 3) (l := 0.0053) (r := 0.0085)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h0 h1 h4 (by norm_num) (by norm_num)
    rw [neg_mul,neg_div] at hm
    unfold triad11U triad11Jet
    constructor <;> linarith only [hm.1,hm.2]
  have hm := triad11_ratio (k := 4) (l := 0.083) (r := 0.136)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h0 h1 h5 (by norm_num) (by norm_num)
  rw [neg_mul,neg_div] at hm
  unfold triad11V triad11Jet
  constructor <;> linarith only [hm.1,hm.2]

end Selection
