import Cap10Base

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def clip10H (a t : ℝ) := max (t-a) 0
def clip10U (a : ℝ) := gaussianPDFReal 0 1 a - a*gaussianPhi (-a)
def clip10V (a : ℝ) := gaussianPhi (-a)-a*clip10U a
def clip10T (a : ℝ) := 2*clip10U a-a*clip10V a
def clip10Y (a t : ℝ) := clip10H a t-clip10U a
def clip10Var (a : ℝ) := clip10V a - (clip10U a)^2
def clip10Third (a : ℝ) := clip10T a-3*clip10U a*clip10V a+2*(clip10U a)^3
def clip10Raw (a : ℝ) (n : ℕ) := ∫ t in Ioi a, gaussianPDFReal 0 1 t * (t-a)^n

theorem clip10_base : osc9Density 0 (fun _ => 1) = gaussianPDFReal 0 1 := by
  ext t
  simp only [osc9Density,sub_zero,mul_one,mul_comm (gaussianOmega _),gaussianPhi_mul_omega]

theorem clip10_normal : gaussianReal 0 1 = osc9Measure 0 (fun _ => 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,osc9Measure,clip10_base]
  rfl

theorem clip10_integral (f : ℝ → ℝ) :
    (∫ t, f t ∂gaussianReal 0 1) = ∫ t, gaussianPDFReal 0 1 t * f t := by
  rw [clip10_normal,cap10_convert _ cap10_normal.mono cap10_normal.nn,cap10Int,clip10_base]

theorem clip10_int {f : ℝ → ℝ} (hf : Pg9 f) : Integrable f (gaussianReal 0 1) := by
  rw [clip10_normal]
  exact hf.integral cap10_normal.offset cap10_normal.mono cap10_normal.nn
    ⟨1,by rintro _ ⟨_,rfl⟩; exact le_rfl⟩

theorem clip10_raw_int (a : ℝ) (n : ℕ) :
    Integrable (fun t => gaussianPDFReal 0 1 t * (t-a)^n) := by
  rw [← clip10_base]
  exact cap10_int cap10_normal.offset cap10_normal.mono cap10_normal.nn
    ⟨1,by rintro _ ⟨_,rfl⟩; exact le_rfl⟩ ((Pg9.arg.sub (Pg9.cn a)).pow n)

theorem clip10_value (a : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (∫ t, (clip10H a t)^n ∂gaussianReal 0 1) = clip10Raw a n := by
  rw [clip10_integral,clip10Raw,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : a < t
  · rw [indicator_of_mem (mem_Ioi.mpr h),clip10H,max_eq_left (sub_nonneg.mpr h.le)]
  rw [indicator_of_not_mem (show t ∉ Ioi a from h),clip10H,
    max_eq_right (sub_nonpos.mpr (le_of_not_gt h)),zero_pow hn,mul_zero]

theorem clip10_raw_zero (a : ℝ) : clip10Raw a 0 = gaussianPhi (-a) := by
  simp only [clip10Raw,pow_zero,mul_one,gaussianPhi_density,← integral_Iic_eq_integral_Iio]
  rw [← integral_comp_neg_Ioi a (gaussianPDFReal 0 1)]
  simp only [triad_pdf_even]

end Selection
