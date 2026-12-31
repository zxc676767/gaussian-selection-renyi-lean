import Triad11Seed
import Triad11Ratios

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {J : ℝ → ℝ} {a b c t : ℝ}

theorem Triad11Seed.ratios (h : Triad11Seed J) :
    triad11Q J 0 ∈ Icc (0.76977:ℝ) 0.76984 ∧
    triad11R J 0 ∈ Icc (0.36403:ℝ) 0.36407 := by
  obtain ⟨h0,h1,h2,h3,_⟩ := h
  unfold triad11Q triad11R triad11Jet
  rw [neg_zero]
  constructor
  · exact triad11_ratio (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h0 h1 h2 (by norm_num) (by norm_num)
  exact triad11_ratio (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h0 h1 h3 (by norm_num) (by norm_num)

theorem Triad11Spread.ratios (h : Triad11Spread J (-t)) :
    triad11Q J t ∈ Icc (0.757:ℝ) 0.783 ∧
    triad11R J t ∈ Icc (0.355:ℝ) 0.373 ∧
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

theorem triad11_drift {m q r s : ℝ} (hm : m ∈ Icc (0:ℝ) 1.29)
    (hq : q ∈ Icc (0.757:ℝ) 0.783) (hr : r ∈ Icc (0.355:ℝ) 0.373)
    (hs : s ∈ Icc (-0.0085:ℝ) (-0.0053)) :
    |m*((2*q-1)*q-r)| ≤ 0.12 ∧ |m*((3*q-2)*r-s)| ≤ 0.19 := by
  have h1 := mul_le_mul (show 0.514 ≤ 2*q-1 by linarith only [hq.1]) hq.1 (by norm_num)
    (by linarith only [hq.1])
  have h2 := mul_le_mul (show 2*q-1 ≤ 0.566 by linarith only [hq.2]) hq.2
    (by linarith only [hq.1]) (by norm_num)
  have h3 := mul_le_mul (show 0.271 ≤ 3*q-2 by linarith only [hq.1]) hr.1 (by norm_num)
    (by linarith only [hq.1])
  have h4 := mul_le_mul (show 3*q-2 ≤ 0.349 by linarith only [hq.2]) hr.2
    (by linarith only [hr.1]) (by norm_num)
  have h5 : |(2*q-1)*q-r| ≤ 0.09 := by
    rw [abs_le]; constructor <;> linarith only [h1,h2,hr.1,hr.2]
  have h6 : |(3*q-2)*r-s| ≤ 0.14 := by
    rw [abs_le]; constructor <;> linarith only [h3,h4,hs.1,hs.2]
  rw [abs_mul,abs_mul m,abs_of_nonneg hm.1]
  exact ⟨(mul_le_mul hm.2 h5 (abs_nonneg _) (by norm_num)).trans (by norm_num),
    (mul_le_mul hm.2 h6 (abs_nonneg _) (by norm_num)).trans (by norm_num)⟩

end Selection
