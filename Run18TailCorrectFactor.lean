import Run18TailCorrectPrice
import Run18TailCorrectAlgebra

/-! A common prefactor independent of the alphabet and the law. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

def tailcorr18W (q : ℕ) (u : ℝ) :=
  (centererr18R u / √(centerlaw18K u)) * (u*centerlaw18K u) / (1+u) *
    ((centerlaw18K u)^(q+1)*centerlaw18R u)

theorem tailcorr18_factor (hu : 0 < u) (hk : 0 < centerlaw18K u) (d : ℝ) (q : ℕ) :
    (centerlaw18K u)^q * tailcorr18C u d = tailcorr18W q u * (d/(u*centerlaw18R u)) := by
  rw [←tailcorr18_ratio hk,tailcorr18_identity hu hk,tailcorr18W]
  ring

theorem tailcorr18_weight (hb : Tendsto b F (𝓝[>] 0)) (q : ℕ) :
    Tendsto (fun i => tailcorr18W q (b i)) F (𝓝 0) := by
  have ht := (tendsto_nhdsWithin_iff.mp hb).1.const_add 1
  rw [add_zero] at ht
  have hh := (((tailcorr18_price hb).mul (centerlaw18_center hb)).div ht one_ne_zero).mul
    (tailcorr18_decay hb (q+1))
  rw [mul_zero] at hh
  exact hh

end Selection
