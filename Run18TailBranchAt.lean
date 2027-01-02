import Run18TailRegionResult
import Run18CenterLawInvert

/-! Realizing an endpoint of a compact interval at its exact M coordinate. -/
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

theorem tailbr18_at [NeZero n] (hp : 0 < m) (hx : tailflat18Off n m)
    (hb : Tendsto b F (𝓝[>] 0)) :
    ∀ᶠ i in F, let h := centerlaw18H (b i) m
      centerlaw18M (b i) h = m ∧ h ∈ Ioo 0 (log 2) ∧
      tailflat18Class n (1+b i) h (rung18Index n m) := by
  let f i := centerlaw18H (b i) m
  have he : ∀ᶠ i in F, centerlaw18M (b i) (f i) = m :=
    centerlaw18_paths hb tendsto_const_nhds
  have hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m) :=
    tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)
  filter_upwards [he,centerlaw18_domain hp hb hm,tailflat18_exact hp hx hb hm] with i hi hh ht
  exact ⟨hi,hh.2.1,ht⟩

end Selection
