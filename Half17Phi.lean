import Dot17Table
import TriadMoments
import Mathlib.Tactic.IntervalCases

noncomputable section
namespace Selection

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem half17_nodes (i : ℕ) (hi : i < 64) :
    quad17U (63-i) = -quad17U i ∧ quad17V (63-i) = quad17V i := by
  interval_cases i <;> decide +kernel

theorem half17_point {k i : ℕ} (hk : k < 28) (hi : i < 64) :
    dot17T (27-k) (63-i) = -dot17T k i := by
  have hc : ((27-k:ℕ):ℝ) = 27-(k:ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ 27)]
    norm_num
  rw [dot17T,dot17T,quad17Point,quad17Point,quad17Step,quad17Step,hc,quad17X,
    (half17_nodes i hi).1,Int.cast_neg,quad17X]
  ring

def Half17Phi (u : Dot17Vector) (a : ℝ) : Prop :=
  ∀ k < 14, ∀ i < 64, dot17Factor (u k i) ≤ 1 ∧
    |gaussianPhi (dot17T k i+a) - dot17Factor (u k i)| ≤ 1/10^36

def Half17Mirror (u v : Dot17Vector) : Prop :=
  ∀ k < 28, ∀ i < 64, u k i + v (27-k) (63-i) = 10^36

theorem half17_flip {u v : Dot17Vector} (hs : Half17Mirror u v) : Half17Mirror v u := by
  intro k hk i hi
  have he := hs (27-k) (by omega) (63-i) (by omega)
  rw [show 27-(27-k) = k by omega,show 63-(63-i) = i by omega,add_comm] at he
  exact he

theorem half17_phi {u v : Dot17Vector} {a : ℝ}
    (hu : Half17Phi u a) (hv : Half17Phi v (-a)) (hs : Half17Mirror u v) :
    Dot17Phi u a := by
  intro k hk i hi
  by_cases hl : k < 14
  · exact hu k hl i hi
  have hh := (hv (27-k) (by omega) (63-i) (by omega)).2
  rw [half17_point hk hi,←neg_add] at hh
  have he : dot17Factor (u k i) + dot17Factor (v (27-k) (63-i)) = 1 := by
    rw [dot17Factor,dot17Factor,←add_div,←Nat.cast_add,hs k hk i hi]
    norm_num
  have ht := triad_phi_add_neg (dot17T k i+a)
  constructor
  · linarith only [he,dot17_nonneg (v (27-k) (63-i))]
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh,he,ht]

theorem half17_pair {u v : Dot17Vector} {a : ℝ}
    (hu : Half17Phi u a) (hv : Half17Phi v (-a)) (hs : Half17Mirror u v) :
    Dot17Phi u a ∧ Dot17Phi v (-a) :=
  ⟨half17_phi hu hv hs,half17_phi hv (by simpa only [neg_neg] using hu) (half17_flip hs)⟩

end Selection
