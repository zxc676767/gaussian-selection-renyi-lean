import Run18PeakSeparateLimit

/-! Convergence along the full filter on the split branch. Competitors of the other shape on the same fiber do not affect the conclusion. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ} {P : ι → Fin (c+1+1) → ℝ} {I J : ι → Fin (c+1+1)}

theorem peaksep18_result (hc : 1 ≤ c) (hp : 0 < m)
    (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, peaksep18Data (P i) (b i) (f i) (I i) (J i)) :
    Tendsto (fun i => P i (J i) / centerlaw18R (b i)) F (𝓝 (splitgain18Big c m)) := by
  have ha : ∀ᶠ i in F, tailpass18Approx true (b i) (f i) 0 (P i) := by
    filter_upwards [hv,(centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi hk
    exact ((tailpass18_zero hk).mp hi.1).2.2
  have hh : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (I i) :=
    hv.mono fun _ h => ⟨h.1.1,h.1.2.1,h.2.2.tail_first⟩
  apply tendsto_def.mpr
  intro W hW
  apply mem_iff_ultrafilter.mpr
  intro U hu
  obtain ⟨v,_,hy⟩ := tailpass18_compact hp hb hm hh U hu
  have hw : tailpass18Win true m v := tailpass18_opt (e:=fun _ => 0) hp
    (hb.mono_left hu) (hm.mono_left hu) (hh.filter_mono hu)
    tendsto_const_nhds (ha.filter_mono hu) hy
  exact (peaksep18_limit hc hp (hb.mono_left hu) (hm.mono_left hu)
    (hv.filter_mono hu) hw hy) hW

end Selection
