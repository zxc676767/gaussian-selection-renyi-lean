import Run18DaggerBounds

noncomputable section
open Real Set
namespace Selection

def Dagger18Spec (z : ℝ) :=
  floor18Z < z ∧ (∀ v ∈ Icc (1:ℝ) 2, 0 ≤ dagger18M z v) ∧
    ∃ v ∈ Icc (1:ℝ) 2, dagger18M z v = 0

theorem Dagger18Spec.unique {x z : ℝ} (hx : Dagger18Spec x) (hz : Dagger18Spec z) :
    x = z := by
  obtain ⟨v,hv,he⟩ := hx.2.2
  obtain ⟨u,hu,he'⟩ := hz.2.2
  rcases lt_trichotomy x z with hl|hl|hl
  · exact ((hx.2.1 _ hu |>.trans_lt (dagger18_mono (floor18_z_two.trans hx.1) hl hu.1)).ne'
      he').elim
  · exact hl
  exact ((hz.2.1 _ hv |>.trans_lt (dagger18_mono (floor18_z_two.trans hz.1) hl hv.1)).ne'
    he).elim

theorem Dagger18Point.spec {z d : ℝ} (p : Dagger18Point z d) :
    Dagger18Spec z ∧ ∀ v ∈ Icc (1:ℝ) 2, dagger18M z v = 0 ↔ v = 1+d := by
  have hz : 0 < z := lt_trans (by norm_num : (0:ℝ)<2) p.high
  have he : dagger18M z (1+d) = 0 := by
    rw [dagger18M,add_sub_cancel_left,sub_eq_zero]
    exact p.zero
  refine ⟨⟨p.bounds.1,fun v hv => le_trans (by positivity)
    (p.tangent (zero_le_one.trans hv.1)),1+d,
    ⟨by linarith only [p.lower],by linarith only [p.upper]⟩,he⟩,?_⟩
  intro v hv
  constructor
  · intro h
    by_contra hne
    have ht := p.tangent (zero_le_one.trans hv.1)
    have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    exact (show 0 < z*(v-(1+d))^2/2 by positivity).not_le (ht.trans_eq h)
  rintro rfl
  exact he

def dagger18Z : ℝ := Classical.choose dagger18_exists
def dagger18D : ℝ := Classical.choose (Classical.choose_spec dagger18_exists)
theorem dagger18_point : Dagger18Point dagger18Z dagger18D :=
  Classical.choose_spec (Classical.choose_spec dagger18_exists)

end Selection
