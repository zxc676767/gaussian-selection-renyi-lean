import Ties15Cancel

noncomputable section
open Set Filter Metric Complex
open scoped Topology
namespace Selection

variable {U : Set Space15} {v w : Space15} {f g a : Space15 → ℂ} {L : Form15} {n : ℕ}

theorem Vanish15.divide (h : Vanish15 U L v f n) (ho : IsOpen U)
    (hv : L v = 1) (hf : Regular15 U f) (hw : w ≠ 0) (hw' : L w = 0) :
    ∃ g, Regular15 U g ∧ ∀ p ∈ U, L p^n*g p = f p := by
  induction n generalizing f with
  | zero => exact ⟨f,hf,by simp⟩
  | succ n ih =>
    obtain ⟨a,ha,ha',he⟩ := h.step ho hv hf hw hw'
    obtain ⟨g,hg,he'⟩ := ih ha' ha
    exact ⟨g,hg,fun p hp => by rw [pow_succ',mul_assoc,he' p hp,he p hp]⟩

theorem Vanish15.remove (h : Vanish15 U L v f n) (ho : IsOpen U)
    (ha : ContinuousOn a U) (hne : ∀ p ∈ U, p ≠ 0 → L p = 0 → a p ≠ 0)
    (he : ∀ p ∈ U, a p*g p = f p) : Vanish15 U L v g n := by
  intro p hp hp' hl
  obtain ⟨b,hb,hb'⟩ := h p hp hp' hl
  have hm : line15 p v ⁻¹' U ∈ 𝓝 (0:ℂ) :=
    (line15_pre ho p v).mem_nhds (by simpa only [mem_preimage,line15_zero] using hp)
  have hc : Continuous (line15 p v) := continuous_const.add (continuous_id.smul continuous_const)
  have ht : ContinuousAt (fun z => a (line15 p v z)) 0 :=
    (ha.continuousAt (ho.mem_nhds (show line15 p v 0 ∈ U by rwa [line15_zero]))).comp hc.continuousAt
  have hn : a (line15 p v 0) ≠ 0 := by rw [line15_zero]; exact hne p hp hp' hl
  refine ⟨_,hb.div ht hn,?_⟩
  filter_upwards [hm,ht.eventually_ne hn,hb'] with z hz hz' he'
  change g (line15 p v z) = z^n*(b z/a (line15 p v z))
  rw [←mul_div_assoc,←he',←he _ hz,mul_div_cancel_left₀ _ hz']

theorem regular15_cube {L : Form15} {v : Space15} (ho : IsOpen U)
    (hf : Regular15 U f)
    (h : ∀ p ∈ U, p ≠ 0 → L p = 0 →
      (∀ᶠ z : ℂ in 𝓝 0, f (line15 p v (-z)) = -f (line15 p v z)) ∧
      deriv (fun z => f (line15 p v z)) 0 = 0) :
    Vanish15 U L v f 3 := by
  intro p hp hn hl
  obtain ⟨he,hd⟩ := h p hp hn hl
  apply odd15_cube _ (hf.lines v p) he hd
  exact (line15_pre ho p v).mem_nhds (by simpa only [mem_preimage,line15_zero] using hp)

end Selection
