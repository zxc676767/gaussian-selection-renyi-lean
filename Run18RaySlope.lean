import Run18RayPrice

/-! An explicit positive gap above order one. The inequality
1+x ≤ exp x applied at a negative argument avoids a limit. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open SharpGap

theorem ray18_gap {b L D : ℝ} (hb : 0 < b) (hl : 0 < L) (hd : L < D)
    (hs : 1+b*D ≤ exp (b*L)) : (D-L)/(D*L) ≤ b := by
  have hD := hl.trans hd
  have ht : 1-b*L ≤ exp (-(b*L)) := by linarith only [add_one_le_exp (-(b*L))]
  have hu : (1+b*D)*(1-b*L) ≤ 1 := by
    calc
      _ ≤ (1+b*D)*exp (-(b*L)) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ exp (b*L)*exp (-(b*L)) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hb
  linarith only [hu]

theorem ray18_exp {x y b z g : ℝ} (hx : 0 < x) (hy : 0 < y) (hg : 0 < g)
    (hs : b*y^(b-1)*z ≤ (x^b-y^b)/g) :
    1+b*(z/y*g) ≤ exp (b*(log x-log y)) := by
  have h := (le_div_iff₀ hg).mp hs
  rw [rpow_sub hy,rpow_one] at h
  rw [show b*(log x-log y) = log x*b-log y*b by ring,exp_sub,
    ← rpow_def_of_pos hx,← rpow_def_of_pos hy,le_div_iff₀ (rpow_pos_of_pos hy b)]
  calc
    _ = y^b + b*(y^b/y)*z*g := by ring
    _ ≤ x^b := by linarith only [h]

variable {n : ℕ} [NeZero n] {p v : Fin n → ℝ} {a h : ℝ} {i j k : Fin n}

theorem ray18_slope (hs : PriceSolution a h p v) (ha : 1 < a)
    (hj : 0 < p j) (hji : p j < p i) (he : p k = p j) (hne : j ≠ k)
    (hm : IsLocalMaxOn gaussianWidth (full10Face a h p) p) :
    1+(a-1)*(deriv (gaussianJ p v) (v j)/p j*(v i-v j)) ≤
      exp ((a-1)*(log (p i)-log (p j))) := by
  have hk := hj.trans_eq he.symm
  have hl := hs.ordered ha hj hji
  have hv := le_antisymm (hs.rank_le ha hk he.le) (hs.rank_le ha hj he.ge)
  have hh := hs.bound11_max_split ha hk he.le hji hne hm
  rw [hv,divided,if_pos rfl,hs.rank_deriv hj,divided,if_neg hl.ne,scorePower,
    scorePower,← hs.mass i (hj.trans hji),← hs.mass j hj] at hh
  exact ray18_exp (hj.trans hji) hj (sub_pos.mpr hl) hh

end Selection
