import Seed18Cost
import Cut18Sharp

/-! Nondegeneracy of the uniform cutoff. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {a : ℝ}

theorem seed18_binary {p q : Fin 3 → ℝ} (ha : 1 < a) (hp : Law p) (hq : Law q)
    (he : entropy a p = entropy a q) (hp' : (positiveSupport p).card ≤ 2)
    (hq' : (positiveSupport q).card ≤ 2) : gaussianWidth p = gaussianWidth q := by
  obtain ⟨x,hx,hs⟩ := rank_copy hp hp'
  obtain ⟨y,hy,ht⟩ := rank_copy hq hq'
  rw [hs.width_eq hp hx,ht.width_eq hq hy]
  rw [hs.entropy_eq hp hx ha,ht.entropy_eq hq hy ha] at he
  exact gaussian_binary_constant ha hx hy he

theorem seed18_full :
    ∀ᶠ a in 𝓝[>] (1:ℝ), ∀ p : Fin 3 → ℝ,
      Orbit11Opt false a (entropy a seed18P) p → (positiveSupport p).card = 3 := by
  obtain ⟨u,hu,hw⟩ := seed18_improve
  have hq := seed18_lawQ hu
  filter_upwards [seed18_near seed18_law hq (seed18_gain hu),self_mem_nhdsWithin] with a he ha
  change 1 < a at ha
  intro p hp
  have ht := gaussian_min_strict ha hp.1 hq (hp.2.1.trans_lt he)
    (by rw [hp.2.1]; exact hp.2.2)
  have hn : (positiveSupport p).card ≤ 3 := by simpa using (positiveSupport p).card_le_univ
  have hd : ¬ (positiveSupport p).card ≤ 2 := by
    intro hc
    exact (ht.trans hw).ne (seed18_binary ha hp.1 seed18_law hp.2.1 hc seed18_size.le)
  omega

theorem seed18_failure : ∀ᶠ a in 𝓝[>] (1:ℝ), ¬Cut18Minimal a := by
  filter_upwards [seed18_full,self_mem_nhdsWithin] with a he ha
  change 1 < a at ha
  intro h
  obtain ⟨p,hp⟩ := orbit12_achieved (n := 3) false ha
    (show entropy a seed18P ∈ Icc 0 (log (3:ℕ)) from
      ⟨entropy_nonneg seed18_law ha,entropy_le_log seed18_law ha⟩)
  have hs := entropy_support_lower_bound seed18_law ha
  rw [seed18_size,←h _ _ _ hp,he p hp] at hs
  omega

theorem seed18_cutoff :
    ∃ c ∈ Ioo (1:ℝ) triadOrder, ∃ j, 2 ≤ j ∧ ∃ z ∈ Icc 0 (orbit11UniformWidth j),
      orbit12Cut (j+1) j z = c ∧ Cut18Bounds c ∧
      (∀ a : ℝ, 1 < a →
        (Cut18Minimal a ↔ c < a) ∧ (Cut18Tie j a ↔ a ≤ c)) ∧
      ∀ B : ℝ, 0 ≤ B → (Cut18ExactIntegral B ↔ c-1 ≤ B) := by
  obtain ⟨j,hj,z,hz,c,hc,he,hb,ht⟩ := cut18_exact
  obtain ⟨a,h,h'⟩ := (seed18_failure.and (show ∀ᶠ x in 𝓝[>] (1:ℝ), x ∈ Ioi 1 from
    self_mem_nhdsWithin)).exists
  have ha : 1 < a := h'
  have hle : a ≤ c := le_of_not_gt (fun hh => h ((ht a ha).1.mpr hh))
  subst c
  exact ⟨_,⟨ha.trans_le hle,hc.2⟩,j,hj,z,hz,rfl,hb,ht,fun _ hB =>
    cut18_shortest hj hz hb hB⟩

end Selection
