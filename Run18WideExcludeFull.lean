import Run18WideExcludePath
import Run18TailFlatFilter

/-! Uniform exclusion of every full-support minimizer in the large multiplicity range. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem wideexclude18_full (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    ∀ᶠ i in F, ∀ (n : ℕ) (p : Fin (n+1) → ℝ),
      0 < n → Orbit11Opt false (1+b i) (f i) p → (∀ k, 0 < p k) →
      (n:ℝ) < exp (49/100*centerlaw18K (b i)) := by
  let X := Σ n : ℕ, (Fin (n+1) → ℝ) × Fin (n+1)
  letI : Nonempty X := ⟨⟨0,fun _ => 0,0⟩⟩
  let B (i : ι) (z : X) :=
    0 < z.1 ∧ Orbit11Opt false (1+b i) (f i) z.2.1 ∧ (∀ k, 0 < z.2.1 k) ∧
      (∀ k, z.2.1 k ≤ z.2.1 z.2.2) ∧ exp (49/100*centerlaw18K (b i)) ≤ (z.1:ℝ)
  have he : ∀ᶠ i in F, ∀ z, B i z → False := by
    apply tailflat18_filter
    intro G _ hG z hz
    exact wideexclude18_path (N:=fun i => (z i).1) (P:=fun i => (z i).2.1)
      (J:=fun i => (z i).2.2) hp (hb.mono_left hG) (hm.mono_left hG)
      (hz.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1⟩)
      (hz.mono fun _ hi => hi.2.2.2.2)
  filter_upwards [he] with i hi
  intro n p hn ho hf
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  exact lt_of_not_ge fun h => hi ⟨n,p,j⟩ ⟨hn,ho,hf,fun k => hj k (Finset.mem_univ k),h⟩

end Selection
