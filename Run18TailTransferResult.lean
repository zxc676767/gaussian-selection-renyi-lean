import Run18TailTransferScore
import Run18TailTransferTrap

/-! Convergence to the limiting optimizer set. The vector may
move between equal-cost branches, so the comparison is to a set. -/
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

theorem tailpass18_near {ε : ℝ} (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i))
    (he : Tendsto e F (𝓝 0))
    (ha : ∀ᶠ i in F, tailpass18Approx upper (b i) (f i) (e i) (P i)) (hε : 0 < ε) :
    ∀ᶠ i in F, ∃ v : Fin n → ℝ, tailpass18Win upper m v ∧
      dist (tailwidth18Y (P i) (J i) (b i)) v < ε := by
  let V := ⋃ v : Fin n → ℝ, ⋃ _ : tailpass18Win upper m v, Metric.ball v ε
  have ho : IsOpen V := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hh : ∀ v, tailpass18Win upper m v → v ∈ V :=
    fun v hw => mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨hw,Metric.mem_ball_self hε⟩⟩
  filter_upwards [tailpass18_open hp hb hm hv he ha ho hh] with i hi
  obtain ⟨v,hv'⟩ := mem_iUnion.mp hi
  obtain ⟨hw,ht⟩ := mem_iUnion.mp hv'
  exact ⟨v,hw,ht⟩

theorem tailpass18_unique (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i))
    (he : Tendsto e F (𝓝 0))
    (ha : ∀ᶠ i in F, tailpass18Approx upper (b i) (f i) (e i) (P i))
    (hw : ∀ v : Fin n → ℝ, tailpass18Win upper m v → v = w) :
    Tendsto (fun i => tailwidth18Y (P i) (J i) (b i)) F (𝓝 w) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [tailpass18_near hp hb hm hv he ha hε] with i hi
  obtain ⟨v,hv',ht⟩ := hi
  rwa [hw v hv'] at ht

end Selection
