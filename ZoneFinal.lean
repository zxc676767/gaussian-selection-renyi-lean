import ZoneAll
import GridRate
noncomputable section
open Set Real SharpGap
namespace Selection
def gridTests (y : ℝ) : Prop := zoneTests (momentZoneG gridRate) y
variable {n : ℕ} {p v : Fin n → ℝ} {α h β z : ℝ}
theorem grid_margin (hp : Law p)
    (henv : ∀ t, tiltEnv t * gaussianOmega t ≤ deriv (fun u => log (gaussianK p v (z+u))) t)
    {y : ℝ} (hy : y ∈ Ioo (-3:ℝ) 3) (h : gridTests y) :
    0 < tiltMargin (fun t => gaussianJ p v (z+t)) 0.23 0.091 y :=
  zone_gaussian_margin hp gridRate_valid henv hy h

theorem weighted_of_grid {i j k l : Fin n} (hp : Law p)
    (ht : ∀ y ∈ Ioo (-3:ℝ) 3, gridTests y)
    (hb : 0.23 ≤ β)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k) (hl : 0 < p l)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hz : 6*z ≤ 2*v i+2*v j+v k+v l) (hab : 2*z ≤ v i+v j) :
    let Y := fun x => gaussianJ p v x ^ β
    StrictMonoOn (fun t => deriv Y (z+t) / (1-0.091*t^2/2)) (Icc (-3:ℝ) 3) ∧
    ∀ a b c : ℝ, z-3 ≤ c → a ≤ z+3 → c ≤ b → b ≤ a → c < a → (a+b+c)/3 ≤ z →
      0 < divided Y a b - divided Y b c :=
  zone_weighted hp gridRate_valid ht hb hi hj hk hl hij hik hil hjk hjl hkl hz hab

theorem PriceSolution.two_of_grid (hs : PriceSolution α h p v)
    (ha : 1.23 ≤ α) (hN : 4 ≤ (positiveSupport p).card)
    (ht : ∀ y ∈ Ioo (-3:ℝ) 3, gridTests y) :
    (positiveMasses p).card ≤ 2 :=
  hs.two_of_zone_tests ha hN gridRate_valid ht

theorem PriceSolution.three_of_grid (hs : PriceSolution α h p v)
    (ha : 1.23 ≤ α) (ht : ∀ y ∈ Ioo (-3:ℝ) 3, gridTests y) :
    (positiveMasses p).card ≤ 3 := by
  rcases lt_or_ge (positiveSupport p).card 4 with h'|h'
  · exact (Finset.card_image_le (f := p) (s := positiveSupport p)).trans (by omega)
  exact (hs.two_of_grid ha h' ht).trans (by decide)
end Selection
