import NearMoments

/-! Fixed-score comparison with a translated power of the cdf.
The power can be any positive integer, and the candidate product may
have offsets below its maximum. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection

def nearUniform (k : ℕ) (_ : Fin k) : ℝ := 1/(k:ℝ)

theorem nearUniform_pos {k : ℕ} (hk : 0 < k) (i : Fin k) : 0 < nearUniform k i := by
  unfold nearUniform
  positivity

theorem nearUniform_law {k : ℕ} (hk : 0 < k) : Law (nearUniform k) := by
  refine ⟨fun i => (nearUniform_pos hk i).le,?_⟩
  have h : 0 < (k:ℝ) := by exact_mod_cast hk
  simp only [nearUniform,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem nearUniform_K {k : ℕ} (hk : 0 < k) (t : ℝ) :
    gaussianK (nearUniform k) 0 t = tiltR k t := by
  have hs : positiveSupport (nearUniform k) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr (fun i => mem_positiveSupport.mpr (nearUniform_pos hk i))
  simp only [gaussianK,hs,Pi.zero_apply,sub_zero,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,tiltR,exp_nat_mul,exp_log (gaussianPhi_pos _)]

theorem nearUniform_one (t : ℝ) :
    gaussianK (nearUniform 1) 0 t = gaussianPhi t := by
  rw [nearUniform_K (by decide),tiltR,Nat.cast_one,one_mul,exp_log (gaussianPhi_pos _)]

variable {n k : ℕ} {p v : Fin n → ℝ} {x y : ℝ}

theorem near_compare_lt (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0) (hk : 0 < k)
    (hxy : x ≤ y) (hm : gaussianM p v x < gaussianM (nearUniform k) 0 y) :
    nearSecond p v x ≤ nearSecond (nearUniform k) 0 y := by
  let v' := fun i => v i + x - y
  have hv' (i : Fin n) (hi : 0 < p i) : v' i ≤ 0 := by
    unfold v'
    linarith only [hxy,hv i hi]
  have he (t : ℝ) : gaussianK p v' (t-y) = gaussianK p v (t-x) := by
    unfold gaussianK
    apply Finset.prod_congr rfl
    intro i _
    unfold v'
    rw [show t-y-(v i+x-y) = t-x-v i by ring]
  have ht (t : ℝ) : nearDensity (nearUniform k) 0 y t < nearDensity p v x t ↔
      tiltR k (t-y) / gaussianJ (nearUniform k) 0 (-y) <
        gaussianK p v' (t-y) / gaussianJ p v (-x) := by
    unfold nearDensity
    rw [he,nearUniform_K hk,← div_mul_eq_mul_div,← div_mul_eq_mul_div,
      mul_lt_mul_iff_of_pos_right (gaussianOmega_pos _)]
  apply near_q_compare hp (nearUniform_law hk) hm
  intro a b c hab hbc ha hc
  exact ((ht b).mpr (tiltR_cross hv' k (gaussianJ_pos hp v _)
    (gaussianJ_pos (nearUniform_law hk) 0 _) (sub_lt_sub_right hab y)
    (sub_lt_sub_right hbc y) ((ht a).mp ha) ((ht c).mp hc))).le

theorem near_anchor (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0) (hk : 0 < k)
    (hxy : x ≤ y) (hm : gaussianM p v x = gaussianM (nearUniform k) 0 y) :
    deriv (gaussianM (nearUniform k) 0) y ≤ deriv (gaussianM p v) x := by
  have hq := nearUniform_law hk
  have hb : nearSecond p v x ≤ nearSecond (nearUniform k) 0 y := by
    have h : Tendsto (nearSecond (nearUniform k) 0) (𝓝[>] y)
        (𝓝 (nearSecond (nearUniform k) 0 y)) := (nearSecond_continuous hq 0).continuousWithinAt
    apply ge_of_tendsto h
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : y < t := ht
    exact near_compare_lt hp hv hk (hxy.trans ht'.le)
      (hm.trans_lt (gaussianM_increasing hq 0 ht'))
  rw [nearSecond_eq hp,nearSecond_eq hq,hm]
  exact sub_le_sub_left hb _

end Selection
