import Run18TailTransferLimit

/-! Exact winners as a special case, for either extremum and any
choice of the largest coordinate at each parameter. -/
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

theorem tailpass18_exact [F.NeBot] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Orbit11Opt upper (1+b i) (f i) (P i) ∧
      ∀ k, P i k ≤ P i (J i))
    (hy : Tendsto (fun i => tailwidth18Y (P i) (J i) (b i)) F (𝓝 v)) :
    v ∈ shiftpair18Set n m ∧
      if upper then IsMaxOn shiftpair18Cost (shiftpair18Set n m) v
      else IsMinOn shiftpair18Cost (shiftpair18Set n m) v := by
  refine tailpass18_opt (e:=fun _ => 0) hp hb hm ?_ tendsto_const_nhds ?_ hy
  · exact hv.mono fun _ hi => ⟨hi.1.1,hi.1.2.1,hi.2⟩
  filter_upwards [hv,(centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi hk
  exact ((tailpass18_zero hk).mp hi.1).2.2

end Selection
