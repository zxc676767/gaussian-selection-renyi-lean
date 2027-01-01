import Ties15Regular
import Ties15Odd

noncomputable section
open Set Filter Metric Complex
open scoped Topology
namespace Selection

variable {U : Set Space15} {p v w : Space15} {f g : Space15 → ℂ} {L : Form15} {n : ℕ}

theorem Order15.cancel {a b : ℂ → ℂ} (h : Order15 a (n+1))
    (hc : ContinuousAt b 0) (he : ∀ᶠ z in 𝓝 (0:ℂ), a z = z*b z) : Order15 b n := by
  obtain ⟨u,hu,hf⟩ := h
  have hh : ∀ᶠ z in 𝓝[≠] (0:ℂ), b z = z^n*u z := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (he.and hf),self_mem_nhdsWithin] with z hz hz'
    apply mul_left_cancel₀ (show z ≠ 0 from hz')
    rw [←hz.1,hz.2,pow_succ']
    exact mul_assoc _ _ _
  have hr : ContinuousAt (fun z : ℂ => z^n*u z) 0 := ((continuousAt_id' (0:ℂ)).pow n).mul hu
  have heq : b 0 = (0:ℂ)^n*u 0 :=
    tendsto_nhds_unique (hc.continuousWithinAt (s := ({0} : Set ℂ)ᶜ)).tendsto
      (hr.continuousWithinAt.tendsto.congr' (EventuallyEq.symm hh))
  refine ⟨u,hu,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp hh] with z hz
  by_cases e : z = 0
  · rwa [e]
  exact hz e

def Vanish15 (U : Set Space15) (L : Form15) (v : Space15) (f : Space15 → ℂ) (k : ℕ) :=
  ∀ p ∈ U, p ≠ 0 → L p = 0 → Order15 (fun z => f (line15 p v z)) k

theorem Vanish15.tie (h : Vanish15 U L v f (n+1)) (ho : IsOpen U)
    (hc : ContinuousOn f U) (hw : w ≠ 0) (hw' : L w = 0) :
    ∀ p ∈ U, L p = 0 → f p = 0 := by
  have aux (p : Space15) (hp : p ∈ U) (hne : p ≠ 0) (hl : L p = 0) : f p = 0 := by
    obtain ⟨_,_,he⟩ := h p hp hne hl
    simpa only [line15_zero,zero_pow (Nat.succ_ne_zero n),zero_mul] using he.self_of_nhds
  intro p hp hl
  by_cases h0 : p = 0
  · subst p
    have ht : Tendsto (fun z : ℂ => z • w) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_id.smul (continuous_const (y := w)) :
        Continuous (fun z : ℂ => z • w)).continuousAt.continuousWithinAt
          (s := ({0} : Set ℂ)ᶜ) (x := 0) |>.tendsto
    have he : ∀ᶠ z in 𝓝[≠] (0:ℂ), f (z • w) = 0 := by
      filter_upwards [ht (ho.mem_nhds hp),self_mem_nhdsWithin] with z hz hz'
      exact aux _ hz (smul_ne_zero (show z ≠ 0 from hz') hw) (by rw [map_smul,hw',smul_zero])
    exact tendsto_nhds_unique ((hc.continuousAt (ho.mem_nhds hp)).tendsto.comp ht)
      (tendsto_const_nhds.congr' (EventuallyEq.symm he))
  exact aux p hp h0 hl

theorem Vanish15.step (h : Vanish15 U L v f (n+1)) (ho : IsOpen U)
    (hv : L v = 1) (hf : Regular15 U f) (hw : w ≠ 0) (hw' : L w = 0) :
    ∃ g, Regular15 U g ∧ Vanish15 U L v g n ∧ ∀ p ∈ U, L p*g p = f p := by
  have ht := h.tie ho hf.cont hw hw'
  have hg := hf.div ho hv ht
  have he : ∀ p ∈ U, L p*Div15 L v f p = f p := fun p hp => div15_eq (ht p hp)
  refine ⟨_,hg,?_,he⟩
  intro p hp hn hl
  have hs : line15 p v ⁻¹' U ∈ 𝓝 (0:ℂ) :=
    (line15_pre ho p v).mem_nhds (by simpa only [mem_preimage,line15_zero] using hp)
  apply (h p hp hn hl).cancel ((hg.lines v p).continuousOn.continuousAt hs)
  filter_upwards [hs] with z hz
  simpa only [line15_map,hl,hv,mul_one,zero_add] using (he _ hz).symm

end Selection
