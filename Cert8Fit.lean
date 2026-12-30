import Cert8Positive
import ZoneReduced
import GridFixedSum

/-! The integer comparison gives an explicit positive cosine polynomial
for every row. Only proximity to the finite quadrature samples remains
in this sufficient criterion. -/
noncomputable section
open Real Set Finset
namespace Selection

def cert8Fit (i : Fin 31) (k : ℕ) : ℝ :=
  cert8At (cert8Coeffs i.val) k / 10^30 + if k = 0 then 2/10^18 else 0

theorem cert8_lower (i : Fin 31) (t : ℝ) :
    2/10^18 ≤ zoneCosFit 384 (cert8Fit i) t := by
  have he : zoneCosFit 384 (cert8Fit i) t =
      zoneCosFit 384 (cert8At (cert8Coeffs i.val)) t / 10^30 + 2/10^18 := by
    simp only [zoneCosFit,cert8Fit,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_div,
      div_mul_eq_mul_div]
    simp
  rw [he]
  exact le_add_of_nonneg_left (div_nonneg (cert8_minorant i t) (by norm_num))

def Cert8Node (i : Fin 31) (k : Fin 384) : Prop :=
  |gridFixedTable (zoneJobAt i.castSucc) k.val -
    zoneCosFit 384 (cert8Fit i) (zoneAngle 384 k.val)| ≤ 1/10^24

def Cert8All : Prop := ∀ i k, Cert8Node i k

theorem cert8_true (i : Fin 31) (hc : ∀ k, Cert8Node i k) {y : ℝ} (hy : y ∈ Icc (-3:ℝ) 3) :
    (1:ℝ)/10^18 ≤ zoneB (zoneJobAt i.castSucc) y := by
  let j := zoneJobAt i.castSucc
  have hj : j ∈ zoneJobs := zoneJobAt_mem _
  have hnodes (k : ℕ) (hk : k < 384) :
      |zoneActual j k - zoneCosFit 384 (cert8Fit i) (zoneAngle 384 k)| ≤ 1/10^24 := by
    rw [grid_fixed_actual hj]
    exact hc ⟨k,hk⟩
  let t := arccos (y/3)
  have he : 3*cos t = y := by
    unfold t
    rw [cos_arccos (by linarith [hy.1]) (by linarith [hy.2])]
    ring
  have h1 := zone_expansion_true hj t
  rw [he] at h1
  have h2 := zone_fit_error t hnodes
  rw [zone_bern_repr (by decide : 384 ≤ 8192+1)] at h2
  change |zoneBern 8192 (zoneNormalized j) ((1+cos t)/2) -
    zoneCosFit 384 (cert8Fit i) t| ≤ _ at h2
  change (1:ℝ)/10^18 ≤ zoneB j y
  norm_num at h2
  linarith only [(abs_le.mp h2).1,(abs_lt.mp h1).2,cert8_lower i t]

theorem cert8_grid (hc : Cert8All) {y : ℝ} (hy : y ∈ Icc (-3:ℝ) 3) :
    gridTests y := by
  have hx (j : ZoneJob) (hj : j ∈ zoneJobs) : 0 < zoneB j y := by
    obtain ⟨i,rfl⟩ := zoneJobAt_cover hj
    by_cases hi : i.val < 31
    · exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/10^18)
        (cert8_true ⟨i.val,hi⟩ (hc _) hy)
    have he : i = ⟨31,by decide⟩ := Fin.ext (by change i.val = 31; omega)
    rw [he]
    exact zone_actual_last hy
  exact ⟨hx (.line none (-1.625)) (List.mem_cons_self ..),
    zone_work_of_positive fun j hj => hx j (List.mem_cons_of_mem _ hj)⟩

theorem PriceSolution.two_of_cert8 {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}
    (hs : PriceSolution α h p v) (ha : 1.23 ≤ α) (hn : 4 ≤ (positiveSupport p).card)
    (hc : Cert8All) : (positiveMasses p).card ≤ 2 :=
  hs.two_of_grid ha hn fun _ hy => cert8_grid hc (Ioo_subset_Icc_self hy)

end Selection
