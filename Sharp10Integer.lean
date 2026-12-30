import Sharp10Rule
import Cert8Moments
import Cert8BoxPhi

/-! Directed integer enclosures for the three sampled moments.
The homogeneous product uses its own weights on the fixed rule. -/
noncomputable section
open Real Set Finset
namespace Selection

def sharp10Weights (i : ℕ) (j : Fin 64) : Cert8Box :=
  cert8BoxMul (cert8BoxMul (cert8Panel i) (cert8W j))
    (cert8BoxPow (cert8BoxPhi (cert8T i j)) 3)

theorem sharp10_weights (i : ℕ) (j : Fin 64) : Cert8In (sharp10Weights i j)
    (gridFixedHalf i * zoneW j * sharp10G3 (gridFixedPoint i j)) :=
  ((cert8_panel i).mul (cert8_W j)).mul ((cert8_T i j).phi.pow 3)

theorem sharp10_first : zoneIndex (-10) = 0 := by
  have h := zone_index zone_first_mark
  by_contra hn
  have hl := zone_mesh_strict (Nat.pos_of_ne_zero hn) h.1
  rw [zoneZ_first,h.2] at hl
  exact (lt_irrefl _) hl

theorem sharp10_boxes_rule {f : Cert8Box → Cert8Box} {g : ℝ → ℝ}
    (hf : ∀ {a : Cert8Box} {x : ℝ}, Cert8In a x → Cert8In (f a) (g x)) :
    Cert8In (cert8BoxSum sharp10Weights 0 f)
      (sharp10Rule.value (fun t => sharp10G3 t * g t)) := by
  simp only [cert8BoxSum,sharp10Rule,ZonePlan.value,zoneQRule,zoneSchedule,
    sharp10_first,Nat.zero_add]
  apply cert8_box_sum
  intro i _
  apply cert8_box_sum
  intro j _
  change Cert8In _ (gridFixedHalf i * zoneW j *
    (sharp10G3 (gridFixedPoint i j) * g (gridFixedPoint i j)))
  rw [← mul_assoc]
  exact (sharp10_weights i j).mul (hf (cert8_T i j))

def sharp10Ai := cert8BoxF sharp10Weights 0
def sharp10Bi := cert8BoxM sharp10Weights 0
def sharp10Ci := cert8BoxR sharp10Weights 0

theorem sharp10_integer {a : Cert8Box} {y : ℝ} (ha : Cert8In a y) :
    Cert8In (sharp10Ai a) (sharp10Aq y) ∧ Cert8In (sharp10Bi a) (sharp10Bq y) ∧
    Cert8In (sharp10Ci a) (sharp10Cq y) := by
  unfold sharp10Ai sharp10Bi sharp10Ci cert8BoxF cert8BoxM cert8BoxR
    sharp10Aq sharp10Bq sharp10Cq zoneRawF zoneRawM zoneRawQ
  refine ⟨sharp10_boxes_rule ?_,sharp10_boxes_rule ?_,sharp10_boxes_rule ?_⟩
  · intro b x hb
    exact (hb.sub ha).omega
  · intro b x hb
    exact (hb.sub ha).omega.mul (hb.sub ha).millsL
  intro b x hb
  exact (hb.sub ha).omega.mul (hb.sub ha).millsQ

end Selection
