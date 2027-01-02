import Run18PeakPinResult

/-! The equal-tail region contains a positive entropy and stays away from log two. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

def peakcut18Set (c : ℕ) (u : ℝ) :=
  {h ∈ Ioc 0 (log 2) | peakpin18Flat c u h}

def peakcut18H (c : ℕ) (u : ℝ) := sSup (peakcut18Set c u)

theorem peakcut18_ends (hc : 1 ≤ c) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, (peakcut18Set c u).Nonempty ∧
      ∀ h ∈ peakcut18Set c u, h ≤ log 2 / 2 := by
  have hp := peakpin18_positive hc
  obtain ⟨t,ht,hb⟩ := ordflat18_base hc (half_pos hp) (half_lt_self hp)
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hs : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioc 0 t := Ioc_mem_nhdsGT ht
  filter_upwards [hs,ordsplit18_away hc (half_pos hl)] with u hu hw
  constructor
  · obtain ⟨_,⟨h,hh,he⟩,hf⟩ := hb u hu
    have ha := lt_add_of_pos_right (1:ℝ) hu.1
    obtain ⟨p,ho⟩ := orbit12_achieved true ha
      (Ioo_subset_Icc_self (ordmax18_domain hc ⟨hh.1,hh.2.le⟩))
    exact ⟨h,⟨hh.1,hh.2.le⟩,p,ho,hf h he p ho⟩
  rintro h ⟨hh,p,ho,H⟩
  exact le_of_not_gt fun he => ordmax18_not (hw h hh he.le p ho) H

end Selection
