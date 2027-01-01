import Run18RaceCap

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

theorem race18_move {k : ℕ} [NeZero k] {p : Fin k → ℝ} {b h v : ℝ}
    (s : Rare18Level b h) (hp : Orbit11Opt false (1+b) h p) (hv : 0 ≤ v) :
    let x := min v (floor18U k b)
    ∃ w : ℝ × ℝ, x - 2*b*log 2 ≤ w.1 ∧ w.1 ≤ x ∧
      race18Z b h (gaussianWidth p) ≤ w.2 ∧ Race18Data b h w.1 w.2 := by
  obtain ⟨hr,hk⟩ := rare18_support s hp
  have hn := hr.trans_le hk
  have he := (race18_k (zero_lt_one.trans hn) s.order.1).1
  obtain ⟨r,hr',hl,hu,hw⟩ := race18_round s.order.1 hn (le_min hv he) (min_le_right _ _)
  obtain ⟨z,hz,hd⟩ := race18_trial s hp hr' hl
  exact ⟨(floor18U (r-1) b,z),hu,hw,hz,hd⟩

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {b h : ι → ℝ} {p : ∀ i, Fin (n i) → ℝ} {D U v T : ℝ} {S : Set ℝ}

theorem race18_approx (ho : ∀ᶠ i in l, Rare18Level (b i) (h i) ∧
    Orbit11Opt false (1+b i) (h i) (p i)) (hb : Tendsto b l (𝓝[>] 0)) (hv : 0 ≤ v)
    (ht : Tendsto (fun i => min v (floor18U (n i) (b i))) l (𝓝 v)) :
    ∃ u z : ι → ℝ, Tendsto u l (𝓝 v) ∧
      ∀ᶠ i in l, race18Z (b i) (h i) (gaussianWidth (p i)) ≤ z i ∧
        Race18Data (b i) (h i) (u i) (z i) := by
  let x i := min v (floor18U (n i) (b i))
  let P (i : ι) (w : ℝ × ℝ) := x i - 2*b i*log 2 ≤ w.1 ∧ w.1 ≤ x i ∧
    race18Z (b i) (h i) (gaussianWidth (p i)) ≤ w.2 ∧ Race18Data (b i) (h i) w.1 w.2
  let w i := Classical.epsilon (P i)
  have hh : ∀ᶠ i in l, P i (w i) := ho.mono fun i hi =>
    Classical.epsilon_spec (show ∃ t, P i t from race18_move hi.1 hi.2 hv)
  refine ⟨fun i => (w i).1,fun i => (w i).2,?_,hh.mono fun _ hi => hi.2.2⟩
  have he := ht.sub (floor18_mesh_limit (show Tendsto b l (𝓝 0) from rare18_zero.comp hb))
  rw [sub_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' he ht
    (hh.mono fun _ hi => hi.1) (hh.mono fun _ hi => hi.2.1)

end Selection
