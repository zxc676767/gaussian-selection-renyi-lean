import Run18TailTransferCompact
import Run18TailTransferWinner

/-! No selection of a convergent subsequence is required for
convergence of the normalized score. -/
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

theorem tailpass18_score (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i))
    (he : Tendsto e F (𝓝 0))
    (ha : ∀ᶠ i in F, tailpass18Approx upper (b i) (f i) (e i) (P i))
    (hw : tailpass18Win upper m w) :
    Tendsto (fun i => tailwidth18Z (P i) (b i) (f i)) F
      (𝓝 (tailtay18C*shiftpair18Cost w)) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U hu
  obtain ⟨v,_,hy⟩ := tailpass18_compact hp hb hm hv U hu
  have ht : tailpass18Win upper m v :=
    tailpass18_opt hp (hb.mono_left hu) (hm.mono_left hu) (hv.filter_mono hu)
      (he.mono_left hu) (ha.filter_mono hu) hy
  rw [←tailpass18_same ht hw]
  exact tailwidth18_path hp (hb.mono_left hu) (hm.mono_left hu) (hv.filter_mono hu) hy

theorem tailpass18_value (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Orbit11Opt upper (1+b i) (f i) (P i) ∧
      ∀ k, P i k ≤ P i (J i))
    (hw : tailpass18Win upper m w) :
    Tendsto (fun i => tailwidth18Z (P i) (b i) (f i)) F
      (𝓝 (tailtay18C*shiftpair18Cost w)) := by
  refine tailpass18_score (P:=P) (J:=J) (e:=fun _ => 0) hp hb hm ?_ tendsto_const_nhds ?_ hw
  · exact hv.mono fun _ hi => ⟨hi.1.1,hi.1.2.1,hi.2⟩
  filter_upwards [hv,(centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi hk
  exact ((tailpass18_zero hk).mp hi.1).2.2

end Selection
