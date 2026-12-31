import Orbit11Win
import Orbit11Station
import Pg9Integral

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory ProbabilityTheory
variable {n k l m : ℕ} {α h u v d : ℝ}

def orbit11Weight (k l m : ℕ) (u d w t : ℝ) :=
  orbit11D k l m u d t * gaussianOmega (t-w) * (t-w)

def orbit11Value (k l m : ℕ) (u d : ℝ) :=
  ∫ t, orbit11D k l m u d t *
    (k * (t * gaussianOmega t) + l * ((t+u*d) * gaussianOmega (t+u*d)) +
      m * ((t+d) * gaussianOmega (t+d)))

theorem orbit11_weight_int (hk : 0 < k) (l m : ℕ) (u : ℝ)
    (hv : 0 ≤ v) (hd : 0 ≤ d) :
    Integrable (orbit11Weight k l m u d (-(v*d))) := by
  have ht : Integrable (fun t => orbit11F k l m u v d t * t) := by
    have hc : Continuous (fun t => orbit11F k l m u v d t * t) :=
      (orbit11F_cont _ _ _ _ _ _).mul continuous_id
    apply (pg9_normal 1).mono hc.aestronglyMeasurable
    filter_upwards with t
    rw [pow_one,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right ((orbit11F_dom hk l m u hv hd t).trans
      (le_abs_self _)) (norm_nonneg _)
  have he : orbit11Weight k l m u d (-(v*d)) =
      fun t => orbit11F k l m u v d (t + v*d) * (t + v*d) := by
    ext t
    simp only [orbit11Weight,orbit11F,sub_neg_eq_add,add_sub_cancel_right]
  rw [he]
  exact ht.comp_add_right _

theorem orbit11_value (H : Orbit11Shape k l m u) (hd : 0 < d) :
    orbit11Value k l m u d =
      k * (∫ t, orbit11Weight k l m u d 0 t) +
      l * (∫ t, orbit11Weight k l m u d (-(u*d)) t) +
      m * (∫ t, orbit11Weight k l m u d (-d) t) := by
  have ha : Integrable (orbit11Weight k l m u d 0) := by
    simpa using orbit11_weight_int H.left l m u le_rfl hd.le
  have hb := orbit11_weight_int H.left l m u H.middle.le hd.le
  have hc : Integrable (orbit11Weight k l m u d (-d)) := by
    simpa using orbit11_weight_int H.left l m u zero_le_one hd.le
  have hs : Integrable (fun t => k * orbit11Weight k l m u d 0 t +
      l * orbit11Weight k l m u d (-(u*d)) t) :=
    (ha.const_mul (k:ℝ)).add (hb.const_mul (l:ℝ))
  rw [← integral_mul_left,← integral_mul_left,← integral_mul_left,
    ← integral_add (ha.const_mul (k:ℝ)) (hb.const_mul (l:ℝ)),
    ← integral_add hs (hc.const_mul (m:ℝ))]
  apply integral_congr_ae
  filter_upwards with t
  simp only [orbit11Weight,sub_zero,sub_neg_eq_add]
  ring

namespace Orbit11Block
variable (B : Orbit11Block n k l m)

theorem sum_support (x y z : ℝ) (f : ℝ → ℝ) :
    ∑ i ∈ B.support, f (B.vector x y z i) = k * f x + l * f y + m * f z := by
  have h₁ : (∑ i ∈ B.first, f (B.vector x y z i)) = ∑ _ ∈ B.first, f x :=
    Finset.sum_congr rfl fun _ hi => congrArg f (B.vecA hi)
  have h₂ : (∑ i ∈ B.second, f (B.vector x y z i)) = ∑ _ ∈ B.second, f y :=
    Finset.sum_congr rfl fun _ hi => congrArg f (B.vecB hi)
  have h₃ : (∑ i ∈ B.third, f (B.vector x y z i)) = ∑ _ ∈ B.third, f z :=
    Finset.sum_congr rfl fun _ hi => congrArg f (B.vecC hi)
  rw [support,Finset.sum_union B.split,Finset.sum_union B.ab,h₁,h₂,h₃]
  simp only [Finset.sum_const,nsmul_eq_mul,B.cardA,B.cardB,B.cardC]

theorem width [NeZero n] (R : Orbit11Root k l m α h u) (ha : 1 < α) :
    let d := orbit11Radius k l m α h u
    gaussianWidth (B.ray u d) = orbit11Value k l m u d := by
  intro d
  have hs : PriceSolution α h (B.ray u d) (B.offsets u d) := R.priced ha B
  have he := B.ray_support R.shape d
  rw [← hs.value,orbit11_trial_sum hs.law,he,orbit11_value R.shape (R.scale ha).1]
  simp only [B.kernel he]
  exact B.sum_support 0 (-(u*d)) (-d) (fun w => ∫ t, orbit11Weight k l m u d w t)

end Orbit11Block

def orbit11Width (k l m : ℕ) (α h u : ℝ) :=
  orbit11Value k l m u (orbit11Radius k l m α h u)

theorem Orbit11Root.value [NeZero n] (R : Orbit11Root k l m α h u) (ha : 1 < α)
    (hn : k+l+m ≤ n) : gaussianWidth (orbit11Law α h u hn) = orbit11Width k l m α h u :=
  (Orbit11Block.canon hn).width R ha

end Selection
