import Run18PeakCutEnds

/-! Identify the normalized position of the supremum by bracketing at any two prescribed masses about the limiting threshold. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem peakcut18_limit (hc : 1 ≤ c) :
    Tendsto (fun u => centerlaw18M u (peakcut18H c u))
      (𝓝[>] (0:ℝ)) (𝓝 (splitgain18Threshold c)) := by
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨m,hl,ht⟩ := exists_between (max_lt hx (peakpin18_positive hc))
    obtain ⟨s,hs,hf⟩ := ordflat18_base hc ((le_max_right _ _).trans_lt hl) ht
    have he : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioc 0 s := Ioc_mem_nhdsGT hs
    filter_upwards [he,peakcut18_ends hc] with u hu H
    obtain ⟨hd,⟨h,hh,hm⟩,hq⟩ := hf u hu
    obtain ⟨p,hp⟩ := orbit12_achieved true (lt_add_of_pos_right _ hu.1)
      (Ioo_subset_Icc_self (ordmax18_domain hc ⟨hh.1,hh.2.le⟩))
    have hv : h ∈ peakcut18Set c u := ⟨⟨hh.1,hh.2.le⟩,p,hp,hq h hm p hp⟩
    have hh' : h ≤ peakcut18H c u := le_csSup (show BddAbove (peakcut18Set c u) from
      ⟨_,H.2⟩) hv
    exact ((le_max_left _ _).trans_lt hl).trans_le
      (hm.symm.trans_le ((centerlaw18_mono hu.1 hd).monotone hh'))
  intro x hx
  obtain ⟨m,ht,hl⟩ := exists_between hx
  have hp := (peakpin18_positive hc).trans ht
  have he := (centerlaw18_path (g:=fun _ => m) hp hb tendsto_const_nhds).1
  filter_upwards [peakcut18_ends hc,peakpin18_upper hc ht hb,centerlaw18_d_pos hb,he,
    (tendsto_nhdsWithin_iff.mp hb).2] with u H h hd hm hu
  have ho := centerlaw18_mono hu hd
  have hh : peakcut18H c u ≤ centerlaw18H u m := by
    apply csSup_le H.1
    intro z hz
    exact ho.le_iff_le.mp ((h z hz.1 hz.2).le.trans_eq hm.symm)
  exact ((ho.monotone hh).trans_eq hm).trans_lt hl

end Selection
