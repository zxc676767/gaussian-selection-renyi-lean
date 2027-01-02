import Run18RateShapeCompact
import Run18RateShapeMass
import Run18RateShapePath

/-! First order approximation by one variational problem of exact mass M/D. No compactness hypothesis on the chosen laws is needed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}

theorem rateshape18_result (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i)) :
    Tendsto (fun i => (tailwidth18Z (P i) (b i) (f i) -
      tailtay18C * ratedil18D (b i) * shiftpair18Cost
        (rateshape18V (P i) (J i) (b i) (f i))) / ratescale18R (b i))
      F (𝓝 0) := by
  let Y i := tailwidth18Y (P i) (J i) (b i)
  have hh : ∀ᶠ i in F, ∀ k, 0 ≤ Y i k :=
    hv.mono fun i hi => (tailmass18_delete hi.1 (J i) (centerlaw18_radius _)).1
  have hs : Tendsto (fun i => ∑ k, Y i k) F (𝓝 m) := tailmass18_vector hp hb hm hv
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U hu
  obtain ⟨v,ht⟩ := rateshape18_compact hh hs U hu
  exact rateshape18_path hp (hb.mono_left hu) (hm.mono_left hu) (hv.filter_mono hu) ht

end Selection
