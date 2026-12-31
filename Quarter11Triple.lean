import Quarter11Margin
import Rank8Grid

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open SharpGap
variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {z β α : ℝ}

theorem quarter11_envelope (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hz : 3*z ≤ v i+v j+v k) : Quarter11Envelope p v z := by
  intro t
  rw [(tilt_shift_log p v z t).deriv]
  let s : Finset (Fin n) := {i,j,k}
  have hsub : s ⊆ positiveSupport p := by
    intro r hr
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hr
    rw [mem_positiveSupport]
    rcases hr with rfl|rfl|rfl <;> assumption
  unfold gaussianReverseSum
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => (gaussianOmega_pos _).le))
  simp [s,hij,hik,hjk,add_assoc]
  let u := ((z+t-v i)+(z+t-v j)+(z+t-v k))/3
  have h := gaussianOmega_strictAnti.antitone (show u ≤ t by unfold u; linarith only [hz])
  have h' : 3*gaussianOmega u ≤ gaussianOmega (z+t-v i) +
      (gaussianOmega (z+t-v j) + gaussianOmega (z+t-v k)) := by
    unfold u
    linarith only [long_omega_tangent (((z+t-v i)+(z+t-v j)+(z+t-v k))/3) (z+t-v i),
      long_omega_tangent (((z+t-v i)+(z+t-v j)+(z+t-v k))/3) (z+t-v j),
      long_omega_tangent (((z+t-v i)+(z+t-v j)+(z+t-v k))/3) (z+t-v k)]
  linarith only [h,h']

theorem quarter11_ratio_triple (hs : Quarter11Span (-30000000) 30000000)
    (hp : Law p) (hb : 0.25 ≤ β)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hz : 3*z ≤ v i+v j+v k) :
    StrictMonoOn (fun t => deriv (fun x => gaussianJ p v x ^ β) (z+t) / (1-0.083*t^2/2))
      (Icc (-3:ℝ) 3) := by
  have he := quarter11_envelope hi hj hk hij hik hjk hz
  exact quarter11_mono (gaussianJ_pos hp v) (gaussianJ_differentiable hp v)
    (gaussianJ_twice hp v) hb (fun _ hy => quarter11_margin hp he hs hy)

theorem quarter11_secant (hs : Quarter11Span (-30000000) 30000000)
    (hp : Law p) (ha : 1.25 ≤ α)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : v j ≤ v i) (h2 : v k ≤ v j) (h3 : v k < v i) :
    0 < divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v k) := by
  rcases le_total (9/2 : ℝ) (v i-v k) with hd|hd
  · exact large_gap_secant hp hi hj hij h1 h2 hd (β := α-1) (by linarith)
  have hm := quarter11_ratio_triple hs hp (by linarith : 0.25 ≤ α-1) hi hj hk hij hik hjk
    (by linarith : 3*((v i+v j+v k)/3) ≤ v i+v j+v k)
  exact tilt_weight_short (β := α-1) (κ := 0.083) (v := v) hp (by linarith)
    (by norm_num) (by norm_num) h2 h1 h3 hd hm

end Selection
