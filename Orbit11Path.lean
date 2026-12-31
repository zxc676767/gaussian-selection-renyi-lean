import Orbit11Continuous

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory ProbabilityTheory
variable {k l m : ℕ} {α h u v d : ℝ}

theorem orbit11_no_exchange (ha : 1 < α) {a b c A B C k l m : ℝ}
    (hk : 0 < k) (hl : 0 ≤ l) (hm : 0 < m)
    (hb : 0 ≤ b) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hx : b ≤ a) (hy : c ≤ b) (hu : a ≤ A) (hv : C ≤ c)
    (h₁ : k*a+l*b+m*c = 1) (h₂ : k*A+l*B+m*C = 1)
    (he : k*a^α + l*b^α + m*c^α = k*A^α + l*B^α + m*C^α) :
    a = A ∧ C = c := by
  have h₃ := congrArg (fun t => α * b ^ (α-1)*t) (h₂.trans h₁.symm)
  dsimp only at h₃
  have ht := mul_le_mul_of_nonneg_left (orbit11_tangent ha hb hB) hl
  rcases hu.eq_or_lt with rfl|hu <;> rcases hv.eq_or_lt with rfl|hv
  · exact ⟨rfl,rfl⟩
  · linarith only [mul_lt_mul_of_pos_left (orbit11_below ha hC hy hv) hm,h₃,ht,he]
  · linarith only [mul_lt_mul_of_pos_left (orbit11_above ha hb hx hu) hk,h₃,ht,he]
  exact ((orbit11_exchange ha hk hl hm hb hB hC hx hy hu hv h₁ h₂).ne he).elim

theorem orbit11_angle_first (H : Orbit11Shape k l m u) (J : Orbit11Shape k l m v)
    (hl : 0 < l) (huv : u < v) (hd : 0 < d) :
    orbit11A k l m u d < orbit11A k l m v d := by
  apply orbit11_integral_lt (H.kernel_int d 0) (J.kernel_int d 0)
  intro t
  have hb := pow_lt_pow_left₀ (gaussianPhi_strict
    (add_lt_add_left (mul_lt_mul_of_pos_right huv hd) t)) (gaussianPhi_pos _).le hl.ne'
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left hb (pow_pos (gaussianPhi_pos _) _)) (pow_pos (gaussianPhi_pos _) _))
    (gaussianOmega_pos _)

theorem orbit11_angle_last (hk : 0 < k) (m : ℕ)
    (hl : 0 < l) (huv : u < v) (hd : 0 < d) :
    orbit11C k l m u d < orbit11C k l m v d := by
  have h₁ (w : ℝ) : orbit11C k l m w d = ∫ t, orbit11F k l m w 1 d t := by
    simpa only [orbit11C,one_mul] using orbit11F_integral k l m w 1 d
  rw [h₁,h₁]
  apply orbit11_integral_lt (orbit11F_int hk l m u zero_le_one hd.le)
    (orbit11F_int hk l m v zero_le_one hd.le)
  intro t
  have hb := pow_lt_pow_left₀ (gaussianPhi_strict
    (add_lt_add_left (mul_lt_mul_of_pos_right huv hd) (t-1*d))) (gaussianPhi_pos _).le hl.ne'
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left hb (pow_pos (gaussianPhi_pos _) _)) (pow_pos (gaussianPhi_pos _) _))
    (gaussianOmega_pos _)

end Selection
