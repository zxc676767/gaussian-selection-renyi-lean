import Run18WideExcludeBox
import Run18WideLowerResult

/-! A full-support minimizing path on the large multiplicity scale is impossible. A single ultrafilter supplies both compact limits. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

theorem wideexclude18_path [F.NeBot] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, widelower18Path b f N P J i)
    (he : ∀ᶠ i in F, exp (49/100*centerlaw18K (b i)) ≤ (N i:ℝ)) : False := by
  let U := Ultrafilter.of F
  have hu : (U : Filter ι) ≤ F := Ultrafilter.of_le F
  have hz := (wideexclude18_box (P:=P) (J:=J) hp hb hm (hv.mono
    fun _ hi => ⟨hi.2.1.1,hi.2.1.2.1,hi.2.2.2⟩) he).filter_mono hu
  have h1 : Icc (0:ℝ) (m+1) ∈ U.map (fun i => (1-P i (J i))/centerlaw18R (b i)) :=
    hz.mono fun _ hi => hi.1
  have h2 : Icc (7/10:ℝ) (11/10) ∈ U.map
      (fun i => wideindex18W (N i) (centerlaw18K (b i))) := hz.mono fun _ hi => hi.2
  obtain ⟨s,_,hs⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h1
  obtain ⟨x,hx,hw⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h2
  have hv' := hv.filter_mono hu
  have hl := hv'.mono fun _ hi => And.intro hi.2.1.1 hi.2.1.2.1
  have hb' := hb.mono_left hu
  have hm' := hm.mono_left hu
  have hf := widemass18_floor (P:=P) (J:=J) hb' hm' hl hs
  have ht := widemass18_result (P:=P) (J:=J) hb' hm' (hv'.mono fun _ hi => hi.1) hl hs hw
  have hpos := (mul_pos hp centerlaw18_pos).trans_le hf
  exact widescalar18_result hx hpos ht (widelower18_result hp hb' hm' hv' hpos hs hw)

end Selection
