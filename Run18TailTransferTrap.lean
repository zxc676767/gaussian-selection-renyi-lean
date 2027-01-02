import Run18TailTransferWinner
import Run18TailTransferCompact

/-! Approximate optimizers eventually enter every open neighborhood
of the entire limiting optimizer set, including at ties. -/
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

theorem tailpass18_open (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i))
    (he : Tendsto e F (𝓝 0))
    (ha : ∀ᶠ i in F, tailpass18Approx upper (b i) (f i) (e i) (P i))
    {V : Set (Fin n → ℝ)} (ho : IsOpen V) (hw : ∀ v, tailpass18Win upper m v → v ∈ V) :
    ∀ᶠ i in F, tailwidth18Y (P i) (J i) (b i) ∈ V := by
  apply mem_iff_ultrafilter.mpr
  intro U hu
  obtain ⟨v,_,hy⟩ := tailpass18_compact hp hb hm hv U hu
  have ht : tailpass18Win upper m v :=
    tailpass18_opt hp (hb.mono_left hu) (hm.mono_left hu) (hv.filter_mono hu)
      (he.mono_left hu) (ha.filter_mono hu) hy
  exact hy (ho.mem_nhds (hw v ht))

end Selection
