import Run18PeakBoundaryProfile
import Run18PeakCutResult

/-! Every split competitor is dominated at the cut by continuity from lower entropies. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem peakbd18_left (hc : 1 ≤ c) (hu : 0 < u) (hs : PeakCut18Shape c u s)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    orbit11Track 1 1 c (1+u) s t ≤ tailbr18W (c+1) (1+u) s := by
  have ha := lt_add_of_pos_right (1:ℝ) hu
  have hh := isOpen_Ioo.mem_nhds hs.interior
  have h1 : ContinuousAt (fun h => orbit11Track 1 1 c (1+u) h t) s :=
    (peakbd18_param hc ha ht).track.continuousAt hh
  have h2 := (tailbr18_cont (Nat.succ_pos c) ha).continuousAt hh
  apply le_of_tendsto_of_tendsto (h1.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio s)))
    (h2.tendsto.mono_left nhdsWithin_le_nhds)
  have he : ∀ᶠ h in 𝓝[<] s, h ∈ Ioo 0 s := Ioo_mem_nhdsLT hs.interior.1
  filter_upwards [he] with h H
  have hh' : h ∈ Ioo 0 (log 2) := ⟨H.1,H.2.trans hs.interior.2⟩
  obtain ⟨p,hp,hf,hw⟩ := peakbd18_curve hc ha ht hh'
  obtain ⟨q,ho,hq⟩ := (hs.below h H).1
  have hv := tailbr18_value (Nat.succ_pos c) le_rfl ha hh' ho.1 ho.2.1 hq
  have hm : IsMaxOn gaussianWidth {r | Law r ∧ entropy (1+u) r = h} q := ho.2.2
  exact hw.symm.trans_le ((isMaxOn_iff.mp hm p ⟨hp,hf⟩).trans_eq hv)

end Selection
