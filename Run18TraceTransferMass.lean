import Run18TraceTransferLeader
import Run18TraceLawCost

/-! The entropy of any regular profile stays in the critical regime, with normalized mass tending to the total rescaled follower mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def trtrans18H (n : ℕ) (u y : ℝ) := entropy (1+u) (tailcurve18P n u y)

theorem trtrans18_identity (hu : 0 < u) (hy : y ∈ tailcurve18Range n u) :
    centerlaw18M u (trtrans18H n u y) =
      ((1-tracech18L n u y ^ (1+u))/centerlaw18R u -
        (n:ℝ)*y*(centerlaw18R u*y)^u) / centerlaw18D u := by
  have he := tailmass18_power (tailcurve18_law hy) hu
    (rfl : entropy (1+u) (tailcurve18P n u y) = trtrans18H n u y)
  have hr := centerlaw18_radius u
  rw [tailcurve18_power,Real.rpow_add (mul_pos hr hy.1),Real.rpow_one] at he
  rw [centerlaw18M,trtrans18H,←he,tracech18L, mul_comm (centerlaw18D u), div_mul_eq_div_div]
  congr 1
  field_simp
  ring

theorem trtrans18_mass (n : ℕ) (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto g F (𝓝 m)) :
    Tendsto (fun i => centerlaw18M (b i) (trtrans18H n (b i) (g i))) F (𝓝 ((n:ℝ)*m)) := by
  have ht := ((trtrans18_leader n hp hb hg).sub
    ((hg.const_mul (n:ℝ)).mul (tracech18_follower_limit hp hb hg))).div
      (centerlaw18_d hb) centerlaw18_pos.ne'
  rw [show ((n:ℝ)*m-(n:ℝ)*m*exp (-horizon18Z))/centerlaw18L = (n:ℝ)*m by
    rw [div_eq_iff centerlaw18_pos.ne',centerlaw18L,mul_sub,mul_one]] at ht
  apply ht.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,tailcurve18_path n hp hb hg] with i hi hy
  exact (trtrans18_identity hi hy).symm

end Selection
