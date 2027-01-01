import Run18RaceNormalize
import Run18RacePlan

/-! Each attainable limiting support beats every feasible test support.
This comparison allows unrestricted ties among minimizers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {b h : ι → ℝ} {p : ∀ i, Fin (n i) → ℝ} {D U v T : ℝ} {S : Set ℝ}

theorem Race18Plan.solution [l.NeBot] (s : Race18Plan l b h p D S)
    (hp : 0 ≤ U) (hu : Tendsto (fun i => floor18S (p i) (b i)) l (𝓝 U)) :
    U ∈ S ∧ IsLeast (race18G D '' S) (race18G D U) ∧
      Tendsto (fun i => gaussianWidth (p i)/(h i*√(b i))) l (𝓝 (race18G D U)) := by
  have hm := s.cap.closed l le_rfl inferInstance _ U hp hu (s.box.mono fun _ hi => hi.2)
  have hw := race18_data (z := fun i => race18Z (b i) (h i) (gaussianWidth (p i)))
    s.order s.depth hu s.pos hp (s.opt.mono fun _ hi => race18_fit hi.1 hi.2)
  refine ⟨hm,⟨⟨U,hm,rfl⟩,?_⟩,race18_normalize s.order (s.opt.mono fun _ hi => hi.1) hw⟩
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨h₀,ht⟩ := s.cap.trial v hv
  obtain ⟨u,z,he,hz⟩ := race18_approx s.opt s.order h₀ ht
  have hy := race18_data (z := z) s.order s.depth he s.pos h₀ (hz.mono fun _ hi => hi.2)
  exact le_of_tendsto_of_tendsto hw hy (hz.mono fun _ hi => hi.1)

theorem Race18Plan.value (s : Race18Plan l b h p D S) :
    Tendsto (fun i => gaussianWidth (p i)/(h i*√(b i))) l (𝓝 (sInf (race18G D '' S))) := by
  apply race18_compact (u := fun i => floor18S (p i) (b i)) (s.box.mono fun _ hi => hi.1)
  intro f hf hn x hx hu
  obtain ⟨_,hm,he⟩ := (s.refineFilter hf).solution hx.1 hu
  rw [hm.csInf_eq]
  exact he

end Selection
