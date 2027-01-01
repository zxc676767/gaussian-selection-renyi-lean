import Min12Node
import Min12Region

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {x y a b : ℝ}

theorem min12_node_radius (hx : |x| ≤ 9/4) (hy : |y| ≤ 9/2) :
    (x^2+x*y+y^2)/3 ≤ 16 := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at h₁ h₂
  have h₃ := mul_le_mul hx hy (abs_nonneg y) (by norm_num)
  rw [←abs_mul] at h₃
  linarith only [h₁,h₂,h₃,le_abs_self (x*y)]

theorem min12_small_error (hd : min12d a b ≤ 16) (ha : |a| ≤ 27/4) (hb : |b| ≤ 27/4) :
    |tri8Prob a b-min12Prob a b| ≤ 1/10^89 := by
  have hp : (1:ℝ) < √π := (lt_sqrt (by norm_num)).mpr (by linarith [pi_gt_d2])
  refine (min12_node_probability hd).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [ha,hb,hp]

theorem min12_node_three (hx : |x| ≤ 9/4) (hy : |y| ≤ 9/2) :
    |min12A x y-min12Prob x (x+y)| ≤ 1/10^89 ∧
    |min12B x y-min12Prob (-x) y| ≤ 1/10^89 ∧
    |min12C x y-min12Prob (-(x+y)) (-y)| ≤ 1/10^89 := by
  have hd := min12_node_radius hx hy
  have hx' : |x| ≤ 27/4 := by linarith only [hx]
  have hy' : |y| ≤ 27/4 := by linarith only [hy]
  have hz : |x+y| ≤ 27/4 := (abs_add _ _).trans (by linarith only [hx,hy])
  refine ⟨min12_small_error ?_ hx' hz,min12_small_error ?_ (by rwa [abs_neg]) hy',
    min12_small_error ?_ (by rwa [abs_neg]) (by rwa [abs_neg])⟩ <;>
    unfold min12d <;> linarith only [hd]

def min12Node (i : ℤ) := (4*(i:ℝ)+1)/192

/-- All three probability enclosures at every node of the 124 by 224
spatial table. This bounds the truncation before numerical evaluation. -/
theorem min12_grid (i j : ℤ) (hi : i ∈ Icc (-16:ℤ) 107) (hj : j ∈ Icc (-16:ℤ) 207) :
    let x := min12Node i
    let y := min12Node j
    |min12A x y-min12Prob x (x+y)| ≤ 1/10^89 ∧
    |min12B x y-min12Prob (-x) y| ≤ 1/10^89 ∧
    |min12C x y-min12Prob (-(x+y)) (-y)| ≤ 1/10^89 := by
  have hi₀ : (-16:ℝ) ≤ i := by exact_mod_cast hi.1
  have hi₁ : (i:ℝ) ≤ 107 := by exact_mod_cast hi.2
  have hj₀ : (-16:ℝ) ≤ j := by exact_mod_cast hj.1
  have hj₁ : (j:ℝ) ≤ 207 := by exact_mod_cast hj.2
  apply min12_node_three
  · rw [abs_le,min12Node]
    constructor <;> linarith only [hi₀,hi₁]
  rw [abs_le,min12Node]
  constructor <;> linarith only [hj₀,hj₁]

def min12TabEdge (a b : ℝ) :=
  1/(2*√π) * min12Approx 160 (-(a^2)/4) (min12ξ a b) 1

theorem min12_node_edge (hd : min12d a b ≤ 16) :
    |tri8Weight a b-min12TabEdge a b| < 1/10^90 := by
  have h := min12_d_formula a b
  have hc : |min12ξ a b| ≤ 6 := by
    nlinarith only [h,hd,sq_nonneg a,sq_abs (min12ξ a b),abs_nonneg (min12ξ a b)]
  have hp : (1:ℝ) < √π := (lt_sqrt (by norm_num)).mpr (by linarith [pi_gt_d2])
  have hp' : |1/(2*√π)| ≤ 1 := by
    rw [abs_of_pos (by positivity : (0:ℝ)<1/(2*√π)),div_le_iff₀ (by positivity)]
    linarith only [hp]
  have he := min12_edge_kernel a b 1
  rw [mul_one,mul_one] at he
  rw [he,min12TabEdge,min12ξ,←mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hp').trans_lt
    ((min12_approx_error (by linarith only [sq_nonneg a]) (by linarith only [hd,h]) hc
      (by norm_num : 32 ≤ (↑(160:ℕ):ℝ)+1) (right_mem_Icc.mpr zero_le_one)).trans_lt
      min12_error_160)

theorem min12_node_edges (hx : |x| ≤ 9/4) (hy : |y| ≤ 9/2) :
    |min12X x y-min12TabEdge (x+y) x| < 1/10^90 ∧
    |min12Y x y-min12TabEdge x (x+y)| < 1/10^90 ∧
    |min12Z x y-min12TabEdge (-y) (-(x+y))| < 1/10^90 := by
  have hd := min12_node_radius hx hy
  refine ⟨min12_node_edge ?_,min12_node_edge ?_,min12_node_edge ?_⟩ <;>
    unfold min12d <;> linarith only [hd]

end Selection
