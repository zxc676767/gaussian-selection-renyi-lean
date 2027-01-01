import Run18BridgeSharp

/-! The set of maximizing laws is unchanged for any constraint on the law.
The equality is existential over admissible models at the fixed diameter. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {D w : ℝ} {p : Fin n → ℝ} {S : Set (Fin n → ℝ)}

def bridge18Values {n : ℕ} (D : ℝ) (S : Set (Fin n → ℝ)) :=
  {v | ∃ p ∈ S, Bridge18Feasible D p v}

theorem bridge18_opt (hd : 0 < D) (hs : ∀ p ∈ S, Law p) (hw : IsGreatest (gaussianWidth '' S) w) :
    IsGreatest (bridge18Values D S) (bridge18Scale D * w) ∧
      ∀ p ∈ S, Bridge18Feasible D p (bridge18Scale D * w) ↔ IsMaxOn gaussianWidth S p := by
  have hp := bridge18_pos hd
  obtain ⟨⟨q,hq,hval⟩,h⟩ := hw
  have hu (p) (hS : p ∈ S) : gaussianWidth p ≤ w := h (mem_image_of_mem _ hS)
  constructor
  · constructor
    · exact ⟨q,hq,hval ▸ bridge18_realize D (hs q hq)⟩
    rintro v ⟨p,hpS,hv⟩
    exact (bridge18_le hd hv).trans (mul_le_mul_of_nonneg_left (hu p hpS) hp.le)
  intro p hS
  constructor
  · intro hv
    have he := le_of_mul_le_mul_left (bridge18_le hd hv) hp
    exact fun u hu' => (hu u hu').trans he
  intro hm
  have he : gaussianWidth p = w := le_antisymm (hu p hS) (hval ▸ hm hq)
  exact he ▸ bridge18_realize D (hs p hS)

end Selection
