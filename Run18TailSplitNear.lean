import Run18TailSplitSharp

/-! Above the upper threshold every approximately maximizing law eventually has a unique second atom. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

variable {c : ℕ}

theorem tailsplit18_near (hc : 1 ≤ c) (hp : 0 < m) (hh : splitgain18Threshold c < m)
    {P : ι → Fin (c+1+1) → ℝ} {J : ι → Fin (c+1+1)}
    (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i))
    (he : Tendsto e F (𝓝 0))
    (ha : ∀ᶠ i in F, tailpass18Approx true (b i) (f i) (e i) (P i)) :
    ∀ᶠ i in F, tailsplit18Sharp (tailwidth18Y (P i) (J i) (b i)) := by
  apply tailpass18_open hp hb hm hv he ha (tailsplit18_open _)
  intro v hw
  have h1 : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  have ht := limitpeak18_strict hc ((splitgain18_admissible h1).trans_lt hh)
  have hu : v ∈ limitpeak18Maxima c m := hw
  rw [limitpeak18_above hc hp hh] at hu
  obtain ⟨j,rfl⟩ := hu
  exact tailsplit18_sharp ht j

theorem tailsplit18_exact (hc : 1 ≤ c) (hp : 0 < m) (hh : splitgain18Threshold c < m)
    {P : ι → Fin (c+1+1) → ℝ} {J : ι → Fin (c+1+1)}
    (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Orbit11Opt true (1+b i) (f i) (P i) ∧
      ∀ k, P i k ≤ P i (J i)) :
    ∀ᶠ i in F, tailsplit18Sharp (tailwidth18Y (P i) (J i) (b i)) := by
  refine tailsplit18_near (e:=fun _ => 0) hc hp hh hb hm ?_ tendsto_const_nhds ?_
  · exact hv.mono fun _ hi => ⟨hi.1.1,hi.1.2.1,hi.2⟩
  filter_upwards [hv,(centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi hk
  exact ((tailpass18_zero hk).mp hi.1).2.2

end Selection
