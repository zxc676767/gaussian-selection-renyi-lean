import Run18TailCorrectLimit

/-! Multiplying the correction by any fixed power of the center
still leaves a vanishing error. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

theorem tailcorr18_decay_charge (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto (fun i => (1-P i (J i))/centerlaw18R (b i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i) (q : ℕ) :
    Tendsto (fun i => (centerlaw18K (b i))^q *
      tailcorr18C (b i) (tailcharge18E (P i) (J i) (b i) (f i))) F (𝓝 0) := by
  have ht := (tailcorr18_limit hb hg hv).mul (tailcorr18_decay hb (q+1))
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [(centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi
  exact tailcorr18_ratio hi _ q

theorem tailcorr18_vary (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hl : Tendsto (fun i => b i*log ((N i+1:ℕ) : ℝ)) F (𝓝 0))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i)) (q : ℕ) :
    Tendsto (fun i => (centerlaw18K (b i))^q *
      tailcorr18C (b i) (tailcharge18E (P i) (J i) (b i) (f i))) F (𝓝 0) :=
  tailcorr18_decay_charge hb (tailmass18_vary hp hb hm hl hv)
    (hv.mono fun _ hi => ⟨hi.1,hi.2.1⟩) q

end Selection
