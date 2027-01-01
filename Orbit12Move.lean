import Orbit12Price

/-! The full-support competitor has an upper linear bound under
mixing toward the uniform law. The proof uses a supporting price only. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {α B H : ℝ} {p u c : Fin n → ℝ}

theorem orbit12_mix_near (ha : 1 < α) (hp : Law p) (hu : Law u)
    (hB : gaussianWidth p < B) (hH : entropy α p < H) :
    ∃ t ∈ Ioo (0:ℝ) 1, let q := (1-t) • p + t • u
      Law q ∧ gaussianWidth q < B ∧ entropy α q < H := by
  let f := fun t : ℝ => (1-t) • p + t • u
  have h0 : f 0 = p := by simp [f]
  have hcont : Continuous f := by unfold f;fun_prop
  have hnear : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hL : ∀ᶠ t in 𝓝[>] (0:ℝ), Law (f t) := by
    filter_upwards [hnear] with t ht
    exact (gaussianWidth_strictConcave n).1 hp hu (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel _ _)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 p) := by
    rw [←h0]
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hv : Tendsto f (𝓝[>] 0) (𝓝[{q | Law q}] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,hL⟩
  have hw := (((gaussianWidth_continuous n) p hp).tendsto.comp hv).eventually (gt_mem_nhds hB)
  have he := (((entropy_continuousOn n ha) p hp).tendsto.comp hv).eventually (gt_mem_nhds hH)
  exact (hnear.and (hL.and (hw.and he))).exists

theorem PriceSolution.move12 (hs : PriceSolution α (entropy α p) p c)
    (ha : 1 < α) (hpos : ∀ i, 0 < p i) (hU : entropy α p < log n) :
    ∃ M > (0:ℝ), ∀ B H, gaussianWidth p < B → entropy α p < H →
      ∃ q : Fin n → ℝ, Law q ∧ entropy α p < entropy α q ∧ entropy α q < H ∧
        gaussianWidth q < B ∧ gaussianWidth q < gaussianWidth p +
          M*((∑ i, p i ^ α) - ∑ i, q i ^ α) := by
  let u := nearUniform n
  have hu : Law u := nearUniform_law (NeZero.pos n)
  have he : entropy α u = log n :=
    (entropy_eq_log_iff hu ha).mpr (fun i => by simp [u,nearUniform,one_div])
  let F := fun v : Fin n → ℝ => ∑ i, v i ^ α
  let G := fun v : Fin n → ℝ => ∑ i, v i * c i
  have hf : F u < F p := lt_of_not_ge (fun h =>
    (hU.trans_eq he.symm).not_le ((orbit12_power ha hu hs.law).mpr h))
  let A := |G p-G u|+1
  have hA : 0 < A := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have hG : G p - G u < A := (le_abs_self _).trans_lt (lt_add_one _)
  let M := A/(F p-F u)
  have hM : 0 < M := div_pos hA (sub_pos.mpr hf)
  have hMA : M*(F p-F u) = A := div_mul_cancel₀ _ (sub_pos.mpr hf).ne'
  refine ⟨M,hM,?_⟩
  intro B H hB hH
  obtain ⟨t,ht,hq,hw,he'⟩ := orbit12_mix_near ha hs.law hu hB hH
  let q := (1-t) • p + t • u
  have hc : F q ≤ (1-t)*F p + t*F u :=
    (orbit12_strict_power n ha).convexOn.2 hs.law hu (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel _ _)
  have hdiff : t*(F p-F u) ≤ F p - F q := by linarith only [hc]
  have hf' : F q < F p := sub_pos.mp ((mul_pos ht.1 (sub_pos.mpr hf)).trans_le hdiff)
  have hgain : entropy α p < entropy α q :=
    lt_of_not_ge (fun h => hf'.not_le ((orbit12_power ha hq hs.law).mp h))
  refine ⟨q,hq,hgain,he',hw,?_⟩
  have hcost : gaussianWidth q + G q ≤ gaussianWidth p + G p :=
    hs.bound12 hq (fun i _ => hpos i)
  have hsum : G q = (1-t)*G p + t*G u := by
    simp only [G,q,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      Finset.sum_add_distrib,Finset.mul_sum]
  change gaussianWidth q < gaussianWidth p + M*(F p - F q)
  calc
    _ ≤ gaussianWidth p + t*(G p - G u) := by linarith only [hcost,hsum]
    _ < gaussianWidth p + t*A := add_lt_add_left (mul_lt_mul_of_pos_left hG ht.1) _
    _ = gaussianWidth p + M*(t*(F p-F u)) := by rw [←hMA];ring
    _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hdiff hM.le)

end Selection
