import Nat12Exact
import Ball12Def

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

theorem nat12_abs_cast (x : ℤ) : (x.natAbs:ℝ) = |(x:ℝ)| := by
  rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

theorem nat12_numerator_first (x : ℤ) :
    (↑(442368:ℕ):ℝ)*(-((x:ℝ)/192)^2/4) = -(↑(3*x.natAbs^2:ℕ):ℝ) := by
  rw [Nat.cast_mul,Nat.cast_pow,nat12_abs_cast,sq_abs]
  push_cast
  ring

theorem nat12_numerator_second (x y : ℤ) :
    (↑(442368:ℕ):ℝ)*(-((x:ℝ)/192)^2/4-(min12ξ ((x:ℝ)/192) ((y:ℝ)/192))^2/2) =
      -(↑(4*(x^2-x*y+y^2).natAbs:ℕ):ℝ) := by
  have hn : (0:ℝ) ≤ (x:ℝ)^2-(x:ℝ)*y+(y:ℝ)^2 := by
    nlinarith only [sq_nonneg ((x:ℝ)-y),sq_nonneg (x:ℝ),sq_nonneg (y:ℝ)]
  rw [Nat.cast_mul,nat12_abs_cast,min12ξ,div_pow _ (√6),sq_sqrt (by norm_num : (0:ℝ)≤6)]
  push_cast
  rw [abs_of_nonneg hn]
  ring

theorem nat12_c_factor (x y : ℤ) :
    min12ξ ((x:ℝ)/192) ((y:ℝ)/192)*scoreNormalConst =
      scoreNormalConst/(192*√6)*((2*y-x:ℤ):ℝ) := by
  rw [min12ξ]
  push_cast
  ring

theorem nat12_ray_eq (x y : ℤ) :
    min12Tab ((x:ℝ)/192) ((y:ℝ)/192) =
      nat12Sum (ball12Run x y) (scoreNormalConst/(192*√6)*((2*y-x:ℤ):ℝ)) /
        (nat12Den 442368 160:ℝ) := by
  have h := nat12_integral_eq (by norm_num : (0:ℕ)<442368)
    (nat12_numerator_first x) (nat12_numerator_second x y) 160
  rw [nat12_c_factor] at h
  exact h

theorem nat12_end_eq (x y : ℤ) :
    min12Approx 160 (-((x:ℝ)/192)^2/4) (min12ξ ((x:ℝ)/192) ((y:ℝ)/192)) 1 =
      nat12End (ball12Run x y) (scoreNormalConst/(192*√6)*((2*y-x:ℤ):ℝ)) /
        (nat12Den 442368 160:ℝ) := by
  have h := nat12_edge_eq (by norm_num : (0:ℕ)<442368)
    (nat12_numerator_first x) (nat12_numerator_second x y) 160
  rw [nat12_c_factor] at h
  exact h

theorem nat12_ray_error (x y : ℤ) (hd : min12d ((x:ℝ)/192) ((y:ℝ)/192) ≤ 16) :
    |nat12Sum (ball12Run x y) (scoreNormalConst/(192*√6)*((2*y-x:ℤ):ℝ)) /
        (nat12Den 442368 160:ℝ) - min12I ((x:ℝ)/192) ((y:ℝ)/192)| ≤ 1/10^90 := by
  rw [←nat12_ray_eq,abs_sub_comm]
  exact (min12_node_error hd).le

theorem nat12_kernel_error {a b : ℝ} (hd : min12d a b ≤ 16) :
    |min12Approx 160 (-(a^2)/4) (min12ξ a b) 1 -
        min12Kernel (-(a^2)/4) (min12ξ a b) 1| ≤ 1/10^90 := by
  have h := min12_d_formula a b
  have hc : |min12ξ a b| ≤ 6 := by
    nlinarith only [h,hd,sq_nonneg a,sq_abs (min12ξ a b),abs_nonneg (min12ξ a b)]
  rw [abs_sub_comm]
  exact (min12_approx_error (by linarith only [sq_nonneg a]) (by linarith only [hd,h]) hc
    (by norm_num : 32 ≤ (↑(160:ℕ):ℝ)+1) (right_mem_Icc.mpr zero_le_one)).trans
    min12_error_160.le

theorem nat12_end_error (x y : ℤ) (hd : min12d ((x:ℝ)/192) ((y:ℝ)/192) ≤ 16) :
    |nat12End (ball12Run x y) (scoreNormalConst/(192*√6)*((2*y-x:ℤ):ℝ)) /
        (nat12Den 442368 160:ℝ) -
      min12Kernel (-((x:ℝ)/192)^2/4) (min12ξ ((x:ℝ)/192) ((y:ℝ)/192)) 1| ≤ 1/10^90 := by
  rw [←nat12_end_eq]
  exact nat12_kernel_error hd

end Selection
