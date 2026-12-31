import Triad11Tube
import Triad11Samples

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ}

/-- For a calibrated score, the average over the three label prices is exactly 1/3.
The derivative estimate from the tube controls values between these prices. -/
theorem triad11_zeroth (hp : Law u) (hs : (positiveSupport u).card = 3)
    (hv : ∀ i, 0 < u i → c i ∈ Icc (-0.0001) 0)
    (hc : ∀ i, 0 < u i → u i = gaussianJ u c (c i))
    {z : ℝ} (hz : z ∈ Icc (-0.0001:ℝ) 0) :
    gaussianJ u c z ∈ Icc (0.3332833:ℝ) 0.3333834 := by
  let J := gaussianJ u c
  let I := Icc (-0.0001:ℝ) 0
  have hd (x : ℝ) : HasDerivAt J (deriv J x) x :=
    (gaussianJ_differentiable hp c x).hasDerivAt
  have he (x) (hx : x ∈ I) : |deriv J x| ≤ 0.5 := by
    have ht := abs_le.mp (triad11_tube hp hs hv hx (by norm_num)).2.1
    have hB := triad11_B_initial
    unfold J
    exact abs_le.mpr ⟨by linarith only [ht.1,hB.1],by linarith only [ht.2,hB.2]⟩
  have hm (a b) (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) : |J b-J a| ≤ 0.00005 := by
    obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope J (deriv J) hab
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    have h1 := he t ⟨ha.1.trans ht.1.le,ht.2.le.trans hb.2⟩
    rw [eq,abs_div,abs_of_pos (sub_pos.mpr hab),div_le_iff₀ (sub_pos.mpr hab)] at h1
    linarith only [h1,ha.1,hb.2]
  have hlabel (i) (hi : i ∈ positiveSupport u) : |J z-u i| ≤ 0.00005 := by
    have h := mem_positiveSupport.mp hi
    rw [hc i h]
    change |J z-J (c i)| ≤ _
    rcases lt_trichotomy (c i) z with hlt|eq|hlt
    · exact hm _ _ (hv i h) hz hlt
    · rw [eq,sub_self,abs_zero];norm_num
    rw [abs_sub_comm]
    exact hm _ _ hz (hv i h) hlt
  have h1 := Finset.sum_le_sum (s := positiveSupport u) (f := fun _ => J z-0.00005)
    (g := u) fun i hi => by linarith only [(abs_le.mp (hlabel i hi)).2]
  have h2 := Finset.sum_le_sum (s := positiveSupport u) (f := u)
    (g := fun _ => J z+0.00005) fun i hi => by linarith only [(abs_le.mp (hlabel i hi)).1]
  rw [Finset.sum_const,nsmul_eq_mul,hs,sum_positiveSupport hp] at h1 h2
  push_cast at h1 h2
  change J z ∈ _
  constructor <;> linarith only [h1,h2]

end Selection
