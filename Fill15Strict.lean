import Fill15Final
import Sweep11Closed
import Full10Closed

noncomputable section
open Real Set
namespace Selection

variable {n k l m j : ℕ} [NeZero n] {α h a b u : ℝ} {p : Fin n → ℝ}
  {vertex upper : Bool}

theorem gaussian15_all : Orbit11TwoOn (Ioi 1) := by
  intro t ht d hd q z hp he hm
  exact gaussian15_global (mem_Ioi.mp ht) hp he hm

theorem gaussian15_obstacle (ha : 1 < α) : ¬ Orbit11Obstacle α h :=
  fun hbad => gaussian15_no_exception ha ((gaussian_sweep11_three ha).mp hbad)

theorem gaussian15_final_case {w : Fin n → ℝ} : ¬ Curve10FinalCase α h p w := by
  apply whole10_two_iff.mp
  intro d hd q t z ht hp he hm
  exact gaussian15_global ht hp he hm

theorem gaussian15_cell (hl : 0 < l) (ha : 1 < a) (hab : a ≤ b)
    (B : Orbit11Band (1+l+1) j vertex) : orbit11Cell l j vertex a b = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (orbit11_cell_nonneg _ _ _ _ _)
  intro hx
  obtain ⟨t,ht,z,hc⟩ := (orbit11_sweep hl ha hab).mp ⟨j,vertex,B,hx⟩
  have ht' := ha.trans_le ht.1
  exact gaussian15_obstacle ht' (hc.obstacle ht')

theorem gaussian15_middle :
    orbit11Cell 1 1 false 1.1 1.25 = 0 ∧
    orbit11Cell 1 2 true 1.1 1.25 = 0 ∧
    orbit11Cell 1 2 false 1.1 1.25 = 0 := by
  apply orbit11_middle_two_iff.mp
  intro t ht
  exact gaussian15_all t (lt_of_lt_of_le (by norm_num : (1:ℝ) < 1.1) ht.1)

theorem gaussian15_sweep : sweep11Total sweep11Left sweep11Right = 0 :=
  gaussian_sweep11_all.mp gaussian15_all

/-- The better endpoint in the three-label problem strictly improves
every interior point. Includes the entropy anchor log 2. -/
theorem gaussian15_arc (ha : 1 < α) (hh : h ∈ Ioo 0 (log 3))
    (hu : u ∈ Ioo (0:ℝ) 1) : orbit11End3 α h < orbit11Track 1 1 1 α h u := by
  by_contra! hb
  exact gaussian15_obstacle ha ((gaussian_sweep11_test ha).mpr ⟨hh,u,hu,hb⟩)

theorem gaussian15_strict (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (h3 : 2 < (positiveMasses p).card) :
    orbit11Answer false n α h < gaussianWidth p := by
  refine lt_of_le_of_ne (orbit11_min_bound ha hp he) (fun heq => ?_)
  exact h3.not_le (gaussian15_global ha hp he ((orbit11_min_test ha hp he).mpr heq.symm))

theorem gaussian15_strip (ha : 1 < α) (S : Orbit11Strip upper n k l m h)
    (hl : 0 < l) (hu : u ∈ Ioo (0:ℝ) 1) :
    orbit11Answer false n α h < orbit11Track k l m α h u := by
  obtain ⟨hp,he,hw⟩ := S.feasible ha hu
  rw [← hw]
  apply gaussian15_strict ha hp he
  rw [(S.pattern ha hu).three hl]
  decide

theorem gaussian15_margin (ha : 1 < α) (S : Orbit11Strip upper n k l m h)
    (hl : 0 < l) {K : Set ℝ} (hc : IsCompact K) (hk : K.Nonempty)
    (hi : K ⊆ Ioo (0:ℝ) 1) :
    ∃ δ > 0, ∀ u ∈ K, orbit11Answer false n α h + δ ≤ orbit11Track k l m α h u := by
  obtain ⟨v,hv,hv'⟩ := hc.exists_isMinOn hk ((S.continuous ha).mono hi)
  refine ⟨_,sub_pos.mpr (gaussian15_strip ha S hl (hi hv)),fun u hu => ?_⟩
  linarith only [isMinOn_iff.mp hv' u hu]

end Selection