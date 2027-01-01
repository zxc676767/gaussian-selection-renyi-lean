import Run18BarrierPrices
import Run18BarrierTail

/-! The one-label truncation bound is uniform in the remaining law. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ}

theorem barrier18_threshold (hp : Law p) (i : Fin n) (t z : ℝ) :
    gaussianWidth p ≤ (1-p i)*(t+z) + clip10U z + (↑(n-1 : ℕ) : ℝ)*clip10U t := by
  have h := barrier18_prices hp (fun j => if j = i then -z else t)
  rw [barrier18_charges,barrier18_cost hp,barrier18_reflect] at h
  linarith only [h]

theorem barrier18_upper (hn : 1 < n) (hp : Law p) (i : Fin n) (z : ℝ) :
    gaussianWidth p ≤ (1-p i)*(barrier18K (n-1)+z) + clip10U z +
      barrier18C/(1+(barrier18K (n-1))^2) := by
  exact (barrier18_threshold hp i _ z).trans
    (add_le_add_left (barrier18_low (show 0 < n-1 by omega)) _)

theorem barrier18_profile (hn : 1 < n) (hp : Law p) (i : Fin n)
    (hi : p i ∈ Ioo (0:ℝ) 1) :
    gaussianWidth p ≤ (1-p i)*barrier18K (n-1) + bin18G (p i) +
      barrier18C/(1+(barrier18K (n-1))^2) := by
  obtain ⟨v,hv⟩ := bin18_inverse hi
  have h := barrier18_upper hn hp i v
  rw [←hv,bin18_profile]
  rw [←hv,clip10U] at h
  have he : gaussianPhi (-v) = 1-gaussianPhi v := by linarith only [triad_phi_add_neg v]
  rw [he] at h
  linarith only [h]

end Selection
