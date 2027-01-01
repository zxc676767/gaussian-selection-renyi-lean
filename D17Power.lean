import D17Scale

noncomputable section
namespace Selection

set_option maxHeartbeats 600000 in
theorem d17_power4 {E p P A K U D : ℝ} (hE : 0 ≤ E) (he : E ≤ 2) (hp : 0 < p)
    (hP : 0 < P) (hc : E*p ≤ 12*P) (hA : 0 ≤ A) (h₁ : A^2 ≤ p) (h₂ : A ≤ 10*p)
    (hK : 0 ≤ K) (hk : K ≤ E^6*A/2) (hv : P*D = 1/4*K*U) (hu : U^4 = P) :
    D ≤ 215 := by
  have hs : A^4 ≤ 10^2*p^3 := by
    calc
      A^4 = A^2*A^2 := by ring
      _ ≤ (10*p)^2*p := by gcongr
      _ = _ := by ring
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 215)
  apply le_of_mul_le_mul_left _ (pow_pos hP 4)
  calc
    P^4 * D^4 = (1/4*K)^4*P := by rw [←mul_pow,hv,mul_pow,hu]
    _ ≤ (1/4*(E^6*A/2))^4*P := by gcongr
    _ = E^24 * A^4 * P / 8^4 := by ring
    _ ≤ E^24 * (10^2*p^3) * P / 8^4 := by gcongr
    _ = E^21 * 10^2 * (E*p)^3 * P / 8^4 := by ring
    _ ≤ 2^21 * 10^2 * (12*P)^3 * P / 8^4 := by gcongr
    _ ≤ P^4 * 215^4 := by linarith only [pow_pos hP 4]

set_option maxHeartbeats 600000 in
theorem d17_power8 {E p P A K U D : ℝ} (hE : 0 ≤ E) (he : E ≤ 2) (hp : 0 < p)
    (hP : 0 < P) (hc : E*p ≤ 12*P) (hA : 0 ≤ A) (h₁ : A^2 ≤ p) (h₂ : A ≤ 10*p)
    (hK : 0 ≤ K) (hk : K ≤ E^6*A/2) (hv : P*D = 1/8*K*U) (hu : U^8 = P) :
    D ≤ 215 := by
  have hs : A^8 ≤ 10^6*p^7 := by
    calc
      A^8 = A^6*A^2 := by ring
      _ ≤ (10*p)^6*p := by gcongr
      _ = _ := by ring
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 215)
  apply le_of_mul_le_mul_left _ (pow_pos hP 8)
  calc
    P^8 * D^8 = (1/8*K)^8*P := by rw [←mul_pow,hv,mul_pow,hu]
    _ ≤ (1/8*(E^6*A/2))^8*P := by gcongr
    _ = E^48 * A^8 * P / 16^8 := by ring
    _ ≤ E^48 * (10^6*p^7) * P / 16^8 := by gcongr
    _ = E^41 * 10^6 * (E*p)^7 * P / 16^8 := by ring
    _ ≤ 2^41 * 10^6 * (12*P)^7 * P / 16^8 := by gcongr
    _ ≤ P^8 * 215^8 := by linarith only [pow_pos hP 8]

end Selection