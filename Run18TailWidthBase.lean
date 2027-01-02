import Run18StarPowerSum
import Run18TailChargeAtom

/-! Center the exact Gaussian width using a constant depending
only on the entropy and the order. The score is independent of
the coordinate chosen to represent its tail. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

variable {a ε : ℝ}

def tailwidth18Z (p : Fin (n+1) → ℝ) (u h : ℝ) :=
  (√(centerlaw18K u))^3 * (gaussianWidth p / centerlaw18R u -
    centererr18R u * (tailcharge18B u h / (1+u)))

def tailwidth18Y (p : Fin (n+1) → ℝ) (j : Fin (n+1)) (u : ℝ) :=
  tailmass18Delete p j (centerlaw18R u)

theorem tailwidth18_binary (hp : Law p) (j : Fin (n+1)) (u : ℝ) :
    (∑ k, quant18W (centerlaw18R u * tailwidth18Y p j u k)) = star18Cost p j := by
  have he : (∑ k, quant18W (centerlaw18R u * tailwidth18Y p j u k)) =
      ∑ k, quant18W (p (j.succAbove k)) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [tailwidth18Y,tailmass18Delete,mul_div_cancel₀ _ (centerlaw18_radius u).ne']
  rw [he,star18_erase hp,Finset.sum_erase_eq_sub (Finset.mem_univ _),
    Fin.sum_univ_succAbove (fun k => √2 * bin18G (p k)) j,add_sub_cancel_left]
  rfl

theorem tailwidth18_order {p' : Fin (n+1) → ℝ} (hk : 0 < centerlaw18K u) (h : ℝ) :
    tailwidth18Z p u h ≤ tailwidth18Z p' u h ↔ gaussianWidth p ≤ gaussianWidth p' := by
  have hc := pow_pos (sqrt_pos.mpr hk) 3
  rw [tailwidth18Z,tailwidth18Z,mul_le_mul_iff_of_pos_left hc,sub_le_sub_iff_right,
    div_le_div_iff_of_pos_right (centerlaw18_radius _)]

end Selection
