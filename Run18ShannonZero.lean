import Run18TraceLow

/-! The zero-diameter endpoint. The comparison holds for every mass
constraint, although a ratio with zero denominator would be vacuous. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {v : ℝ}

theorem shannon18_zero_le (hv : Bridge18Feasible 0 p v) : v ≤ 0 := by
  have hf : Continuous (fun d => bridge18Scale d * gaussianWidth p) := by
    unfold bridge18Scale
    fun_prop
  have h : Tendsto (fun d => bridge18Scale d * gaussianWidth p) (𝓝[>] 0) (𝓝 0) := by
    simpa only [bridge18Scale,zero_div,zero_mul] using
      (hf.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  refine ge_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  apply bridge18_le (show 0 < d from hd)
  obtain ⟨Ω,inst,μ,hμ,G,m,A,I,hl,he,hi,hm,hr⟩ := hv
  refine ⟨Ω,inst,μ,hμ,G,m,A,I,hl,?_,hi,hm,hr⟩
  intro i j
  exact (he i j).trans (by rw [zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg d)

theorem shannon18_zero (hp : Law p) :
    IsGreatest {v | Bridge18Feasible 0 p v} 0 := by
  refine ⟨?_,fun _ hv => shannon18_zero_le hv⟩
  simpa only [bridge18Scale,zero_div,zero_mul] using bridge18_realize 0 hp

theorem shannon18_flat {S : Set (Fin n → ℝ)} (hs : ∃ q ∈ S, Law q) :
    IsGreatest (bridge18Values 0 S) 0 ∧ (∀ p ∈ S, Law p → Bridge18Feasible 0 p 0) := by
  obtain ⟨q,hq,hl⟩ := hs
  refine ⟨⟨⟨q,hq,(shannon18_zero hl).1⟩,?_⟩,fun _ _ hp => (shannon18_zero hp).1⟩
  rintro v ⟨_,_,hv⟩
  exact shannon18_zero_le hv

end Selection
