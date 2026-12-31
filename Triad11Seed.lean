import Triad11Dense

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {a b c s : ℝ}

def Triad11Seed (J : ℝ → ℝ) :=
  J 0 ∈ Icc (0.333329:ℝ) 0.3333334 ∧
  deriv J 0 ∈ Icc (0.423136:ℝ) 0.4231422 ∧
  deriv (deriv J) 0 ∈ Icc (0.413491:ℝ) 0.413505 ∧
  triad11J3 J 0 ∈ Icc (0.248228:ℝ) 0.248234 ∧
  triad11J4 J 0 ∈ Icc (-0.00612:ℝ) (-0.00578)

set_option maxHeartbeats 800000 in
theorem triad11_seed (hz : a+b+c = 0) (hr : a^2+b^2+c^2 ≤ 0.000024) :
    Triad11Seed (triad11Sym a b c) := by
  have hk := triad11_scale_bound hr
  obtain ⟨h0,h1,h2,h3,h4,_⟩ := triad11_centered_estimates hz
    (show |(0:ℝ)| ≤ 0.02 by norm_num)
  rw [sharp9_P0] at h0
  have hp : 0 ≤ triad11Scale a b c := by linarith only [hk.1]
  have hb := triad11_B_initial
  have hc := sharp10_C_origin
  have hd := sharp10_D_origin
  have he := triad11_E_initial.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor <;> linarith only [h0.1,h0.2,hk.1]
  · constructor <;> linarith only [h1.1,h1.2,hb.2,hk.1,mul_le_mul_of_nonneg_left hb.1 hp]
  · constructor <;> linarith only [h2.1,h2.2,hk.1,hk.2,mul_le_mul_of_nonneg_left hc.1 hp,
      mul_le_mul_of_nonneg_left hc.2 hp]
  · constructor <;> linarith only [h3.1,h3.2,hk.1,hk.2,mul_le_mul_of_nonneg_left hd.1 hp,
      mul_le_mul_of_nonneg_left hd.2 hp]
  constructor <;> linarith only [(abs_le.mp h4).1,(abs_le.mp h4).2,hk.1,hk.2,
    mul_le_mul_of_nonneg_left he.1 hp,mul_le_mul_of_nonneg_left he.2 hp]

theorem triad11_fifth_bounds (hz : a+b+c = 0) (hr : a^2+b^2+c^2 ≤ 0.000024)
    (hs : |s| ≤ 0.004) :
    -triad11J5 (triad11Sym a b c) s ∈ Icc (0.0979:ℝ) 0.1421 := by
  have hk := triad11_scale_bound hr
  have hp : 0 ≤ triad11Scale a b c := by linarith only [hk.1]
  have he := triad11_D5_local hs
  have h5 := (triad11_centered_estimates hz (hs.trans (by norm_num))).2.2.2.2.2
  constructor <;> linarith only [(abs_le.mp h5).1,(abs_le.mp h5).2,hk.1,hk.2,
    mul_le_mul_of_nonneg_left he.1 hp,mul_le_mul_of_nonneg_left he.2 hp]

def Triad11Spread (J : ℝ → ℝ) (s : ℝ) :=
  J s ∈ Icc (0.3316:ℝ) 0.33505 ∧
  deriv J s ∈ Icc (0.42145:ℝ) 0.42483 ∧
  deriv (deriv J) s ∈ Icc (0.41249:ℝ) 0.41452 ∧
  triad11J3 J s ∈ Icc (0.24818:ℝ) 0.24828 ∧
  -triad11J4 J s ∈ Icc (0.0052:ℝ) 0.0067 ∧
  -triad11J5 J s ∈ Icc (0.0979:ℝ) 0.1421

set_option maxHeartbeats 900000 in
theorem triad11_spread (hz : a+b+c = 0) (hr : a^2+b^2+c^2 ≤ 0.000024)
    (hs : |s| ≤ 0.004) : Triad11Spread (triad11Sym a b c) s := by
  let J := triad11Sym a b c
  have hd4 (t : ℝ) : HasDerivAt (triad11J4 J) (triad11J5 J t) t :=
    (triad11_fifth triad11N ![a,b,c] t).2.differentiableAt.hasDerivAt
  have hd3 (t : ℝ) : HasDerivAt (triad11J3 J) (triad11J4 J t) t :=
    (triad11_fourth triad11N ![a,b,c] t).2.differentiableAt.hasDerivAt
  have hd2 (t : ℝ) : HasDerivAt (deriv (deriv J)) (triad11J3 J t) t :=
    (gaussianJ_thrice triad11N ![a,b,c] t).hasDerivAt
  have hd1 (t : ℝ) : HasDerivAt (deriv J) (deriv (deriv J) t) t :=
    (gaussianJ_twice triad11N ![a,b,c] t).hasDerivAt
  have hd0 (t : ℝ) : HasDerivAt J (deriv J t) t :=
    (gaussianJ_differentiable triad11N ![a,b,c] t).hasDerivAt
  have h : Triad11Seed J := triad11_seed hz hr
  obtain ⟨a0,a1,a2,a3,a4⟩ := h
  have h5 (t) (ht : |t| ≤ 0.004) : -triad11J5 J t ∈ Icc (0.0979:ℝ) 0.1421 :=
    triad11_fifth_bounds hz hr ht
  have h4 (t) (ht : |t| ≤ 0.004) : -triad11J4 J t ∈ Icc (0.0052:ℝ) 0.0067 := by
    have hb (z) (h : |z| ≤ 0.004) : |triad11J5 J z| ≤ 0.1421 :=
      abs_le.mpr ⟨by linarith only [(h5 z h).2],by linarith only [(h5 z h).1]⟩
    have hh := abs_le.mp (triad11_small_move hd4 ht hb)
    constructor <;> linarith only [a4.1,a4.2,hh.1,hh.2]
  have h3 (t) (ht : |t| ≤ 0.004) : triad11J3 J t ∈ Icc (0.24818:ℝ) 0.24828 := by
    have hb (z) (h : |z| ≤ 0.004) : |triad11J4 J z| ≤ 0.0067 :=
      abs_le.mpr ⟨by linarith only [(h4 z h).2],by linarith only [(h4 z h).1]⟩
    have hh := abs_le.mp (triad11_small_move hd3 ht hb)
    constructor <;> linarith only [a3.1,a3.2,hh.1,hh.2]
  have h2 (t) (ht : |t| ≤ 0.004) : deriv (deriv J) t ∈ Icc (0.41249:ℝ) 0.41452 := by
    have hb (z) (h : |z| ≤ 0.004) : |triad11J3 J z| ≤ 0.24828 :=
      abs_le.mpr ⟨by linarith only [(h3 z h).1],(h3 z h).2⟩
    have hh := abs_le.mp (triad11_small_move hd2 ht hb)
    constructor <;> linarith only [a2.1,a2.2,hh.1,hh.2]
  have h1 (t) (ht : |t| ≤ 0.004) : deriv J t ∈ Icc (0.42145:ℝ) 0.42483 := by
    have hb (z) (h : |z| ≤ 0.004) : |deriv (deriv J) z| ≤ 0.41452 :=
      abs_le.mpr ⟨by linarith only [(h2 z h).1],(h2 z h).2⟩
    have hh := abs_le.mp (triad11_small_move hd1 ht hb)
    constructor <;> linarith only [a1.1,a1.2,hh.1,hh.2]
  have hb (z) (h : |z| ≤ 0.004) : |deriv J z| ≤ 0.42483 :=
    abs_le.mpr ⟨by linarith only [(h1 z h).1],(h1 z h).2⟩
  have hh := abs_le.mp (triad11_small_move hd0 hs hb)
  refine ⟨?_,h1 s hs,h2 s hs,h3 s hs,h4 s hs,h5 s hs⟩
  change J s ∈ _
  constructor <;> linarith only [a0.1,a0.2,hh.1,hh.2]

end Selection
