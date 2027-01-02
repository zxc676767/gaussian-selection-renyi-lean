import Run18OrderPathBase
import Run18RareHead
import Run18TailMassAtom

/-! A dimension-free bound on the power deficit at a second order uses only the entropy at the first. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem ordupper18_bound (hu : 0 < u) (hv : 0 < v) (hp : Law p)
    (he : entropy (1+u) p = h) :
    1 - ∑ i, (p i)^(1+v) ≤ (1+v)*h := by
  obtain ⟨j,hj⟩ := rare18_large hp hu he
  have hs := Finset.single_le_sum
    (f := fun i => (p i)^(1+v)) (fun i _ => Real.rpow_nonneg (hp.1 i) _) (Finset.mem_univ j)
  have ht := (tailmass18_top (hp.1 j) hv).trans hs
  have hg : 1-p j ≤ h := by linarith only [hj,add_one_le_exp (-h)]
  exact (sub_le_comm.mp ht).trans (mul_le_mul_of_nonneg_left hg (by positivity))

def ordupper18H (v x : ℝ) := x*(centerlaw18D v*centerlaw18R v)/(1+v)

theorem ordupper18_pos (hv : 0 < v) (hd : 0 < centerlaw18D v) (hx : 0 < x) :
    0 < ordupper18H v x :=
  div_pos (mul_pos hx (mul_pos hd (centerlaw18_radius _))) (by positivity)

theorem ordupper18_small (hu : 0 < u) (hv : 0 < v) (hd : 0 < centerlaw18D v)
    (hp : Law p) (he : entropy (1+u) p = h) (hh : h < ordupper18H v x) :
    ordpath18M p v < x := by
  apply (div_lt_iff₀ (mul_pos hd (centerlaw18_radius v))).mpr
  apply (ordupper18_bound hu hv hp he).trans_lt
  rw [mul_comm]
  exact (lt_div_iff₀ (by positivity : 0 < 1+v)).mp hh

end Selection
