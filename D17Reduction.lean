import D17Positive
import D17Analytic
import D16Window

noncomputable section
open Set
namespace Selection

/-- The residual numerical obligation concerns only the real values at
the shifted sites. It is deliberately separate from the integer checks. -/
def D17Rounding : Prop := ∀ d, Diag17Enclosed d (chart12Table (d17Fn d))

theorem d17_triangle {d : Bool} (hr : Diag17Enclosed d (chart12Table (d17Fn d)))
    {x y : ℝ} (hx : x ∈ Ioc (0:ℝ) (23/12)) (hy : y ∈ Ioc (0:ℝ) 4)
    (hs : x+y < 4) : 0 < d16Kernel x y (d17Order d) := by
  obtain ⟨_,he⟩ := d17_analytic d
  have hp := diag17_positive he hr hx hy hs
  have hz : 0 < (x*y*(x+y))^2 :=
    pow_pos (mul_pos (mul_pos hx.1 hy.1) (add_pos hx.1 hy.1)) _
  unfold d17Fn d17Test at hp
  rwa [lt_div_iff₀ hz,zero_mul] at hp

theorem d17_check {d : Bool} (hr : Diag17Enclosed d (chart12Table (d17Fn d))) :
    D16Check (d17Order d) := by
  rintro x y ⟨hx,hy,h1,_,h2,_⟩
  exact d17_triangle hr ⟨hx,by linarith only [h1]⟩ ⟨hy,by linarith only [hx,h2]⟩ h2

theorem d17_interval (hr : D17Rounding) {x y t : ℝ}
    (hx : x ∈ Ioc (0:ℝ) (23/12)) (hy : y ∈ Ioc (0:ℝ) 4)
    (hs : x+y < 4) (ht : t ∈ Icc (1/8:ℝ) (1/4)) :
    0 < d16Kernel x y t :=
  d16_kernel_interval hx.1 hy.1 (by norm_num) (by norm_num) ht
    (d17_triangle (hr true) hx hy hs) (d17_triangle (hr false) hx hy hs)

variable {n : ℕ} {u v : Fin n → ℝ} {i j k : Fin n} {α h T η : ℝ}

set_option maxHeartbeats 1000000 in
theorem PriceSolution.d17_exclude (hs : PriceSolution α h u v)
    (hr : D17Rounding) (ha : 1 < α)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hn : (positiveSupport u).card = 3)
    (hT : 0 < T) (hc : ∀ l ∈ positiveSupport u, v l = η + T * (u l)^(α-1)) :
    ¬ diagonalTest α T u v (blockStep u i j 1 ((v k-v j)/(v i-v k))) := by
  have hL := d17_check (d := true) (hr true)
  have hR := d17_check (d := false) (hr false)
  simp only [d17Order,if_true,Bool.false_eq_true,if_false] at hL hR
  exact hs.d16_exclude_of_checks hL hR ha hj hjk hki hn hT hc

end Selection