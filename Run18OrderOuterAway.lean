import Run18TailFlatOrbit
import Full18Shape

/-! At entropies bounded away from zero the full pattern yields a single permutation orbit uniformly near order one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ordouter18_away (n : ℕ) [NeZero n] (he : 0 < ε) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h ∈ Ico ε (log ↑(n+1 : ℕ)), tailflat18Class n (1+u) h n := by
  obtain ⟨c,hc,hf⟩ := full18_iff (n+1) he
  have hu : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioo 0 (c-1) := Ioo_mem_nhdsGT (sub_pos.mpr hc)
  filter_upwards [hu] with u hu
  intro h hh
  have ha := lt_add_of_pos_right (1:ℝ) hu.1
  have ht := hf (1+u) ⟨ha,by linarith only [hu.2]⟩ h hh
  rw [Nat.add_sub_cancel] at ht
  obtain ⟨q,hq⟩ := orbit12_achieved (n:=n+1) false ha
    (show h ∈ Icc 0 (log ↑(n+1 : ℕ)) from ⟨he.le.trans hh.1,hh.2.le⟩)
  refine ⟨ht,q,hq,fun p => ⟨fun hp => ?_,?_⟩⟩
  · exact tailflat18_orbit ha (NeZero.pos n) hp.1 hp.2.1 ((ht p).mp hp).2.2
      hq.1 hq.2.1 ((ht q).mp hq).2.2
  rintro ⟨σ,rfl⟩
  exact full18_permute hq σ

end Selection
