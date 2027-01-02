import Run18TailWidthPath
import Run18RecoverTailResult

/-! Recovery for the exact Gaussian score, simultaneous with the
exact entropy constraint and the prescribed limit of the tail. -/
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

theorem tailpass18_lift (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hw : w ∈ shiftpair18Set n m) :
    Tendsto (fun i => tailwidth18Z (recovertail18Lift (1+b i) (f i) m w)
      (b i) (f i)) F (𝓝 (tailtay18C*shiftpair18Cost w)) :=
  tailwidth18_path (P:=fun i => recovertail18Lift (1+b i) (f i) m w)
    (J:=fun _ => 0) hp hb hm (recovertail18_exact hp hb hm hw) (recovertail18_limit hp hb hm hw)

theorem tailpass18_graph [F.NeBot] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    (v ∈ shiftpair18Set n m ∧ x = tailtay18C*shiftpair18Cost v) ↔
      ∃ Q : ι → Fin (n+1) → ℝ, ∃ L : ι → Fin (n+1),
        (∀ᶠ i in F, Law (Q i) ∧ entropy (1+b i) (Q i) = f i ∧ ∀ k, Q i k ≤ Q i (L i)) ∧
        Tendsto (fun i => tailwidth18Y (Q i) (L i) (b i)) F (𝓝 v) ∧
        Tendsto (fun i => tailwidth18Z (Q i) (b i) (f i)) F (𝓝 x) := by
  constructor
  · rintro ⟨hv,rfl⟩
    exact ⟨fun i => recovertail18Lift (1+b i) (f i) m v,fun _ => 0,
      recovertail18_exact hp hb hm hv,recovertail18_limit hp hb hm hv,
      tailpass18_lift hp hb hm hv⟩
  rintro ⟨Q,L,hv,hy,hz⟩
  exact ⟨tailmass18_location hp hb hm hv hy,tendsto_nhds_unique hz
    (tailwidth18_path hp hb hm hv hy)⟩

end Selection
