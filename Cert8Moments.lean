import Cert8Geom
import Cert8BoxOmega

/-! A directed enclosure of all three moments using the same
55-panel, 64-node, ordered quadrature as the formal certificate. -/
noncomputable section
open Finset
namespace Selection

def cert8BoxL (a : Cert8Box) := a+cert8BoxOmega a
def cert8BoxQ (a : Cert8Box) :=
  cert8BoxSub (cert8BoxPow (cert8BoxL a) 2)
    (cert8BoxSub (cert8BoxConst 1) (cert8BoxMul (cert8BoxL a) (cert8BoxOmega a)))

theorem Cert8In.millsL {a : Cert8Box} {x : ℝ} (ha : Cert8In a x) :
    Cert8In (cert8BoxL a) (Selection.millsL x) := ha.add ha.omega

theorem Cert8In.millsQ {a : Cert8Box} {x : ℝ} (ha : Cert8In a x) :
    Cert8In (cert8BoxQ a) (Selection.millsQ x) := by
  have h1 : Cert8In (cert8BoxConst 1) 1 := by simpa using cert8_box_const 1
  exact (ha.millsL.pow 2).sub (h1.sub (ha.millsL.mul ha.omega))

abbrev Cert8Weights := ℕ → Fin 64 → Cert8Box
def Cert8WeightSpec (w : Cert8Weights) : Prop := ∀ i < 55, ∀ j, Cert8In (w i j) (gridFixedWeight i j)

def cert8BoxSum (w : Cert8Weights) (k : ℕ) (f : Cert8Box → Cert8Box) : Cert8Box :=
  ∑ i ∈ range (55-k), ∑ j : Fin 64, cert8BoxMul (w (k+i) j) (f (cert8T (k+i) j))

theorem cert8_box_sum_rule {w : Cert8Weights} (hw : Cert8WeightSpec w)
    {k : ℕ} {c : ℝ} (hk : gridFixedStart c = k)
    {f : Cert8Box → Cert8Box} {g : ℝ → ℝ}
    (hf : ∀ {a : Cert8Box} {x : ℝ}, Cert8In a x → Cert8In (f a) (g x)) :
    Cert8In (cert8BoxSum w k f) (gridFixedSum c g) := by
  rw [cert8BoxSum,gridFixedSum,hk]
  apply cert8_box_sum
  intro i hi
  have hi' := mem_range.mp hi
  apply cert8_box_sum
  intro j _
  exact (hw _ (by omega) j).mul (hf (cert8_T _ _))

def cert8BoxF (w : Cert8Weights) (k : ℕ) (a : Cert8Box) :=
  cert8BoxSum w k (fun t => cert8BoxOmega (cert8BoxSub t a))
def cert8BoxM (w : Cert8Weights) (k : ℕ) (a : Cert8Box) :=
  cert8BoxSum w k (fun t => cert8BoxMul (cert8BoxOmega (cert8BoxSub t a))
    (cert8BoxL (cert8BoxSub t a)))
def cert8BoxR (w : Cert8Weights) (k : ℕ) (a : Cert8Box) :=
  cert8BoxSum w k (fun t => cert8BoxMul (cert8BoxOmega (cert8BoxSub t a))
    (cert8BoxQ (cert8BoxSub t a)))

theorem cert8_moments {w : Cert8Weights} (hw : Cert8WeightSpec w)
    {k : ℕ} {c y : ℝ} (hk : gridFixedStart c = k) {a : Cert8Box} (ha : Cert8In a y) :
    Cert8In (cert8BoxF w k a) (gridFixedF c y) ∧
    Cert8In (cert8BoxM w k a) (gridFixedM c y) ∧
    Cert8In (cert8BoxR w k a) (gridFixedQ c y) := by
  unfold cert8BoxF cert8BoxM cert8BoxR gridFixedF gridFixedM gridFixedQ
  refine ⟨cert8_box_sum_rule hw hk ?_,cert8_box_sum_rule hw hk ?_,cert8_box_sum_rule hw hk ?_⟩
  · intro b x hb
    exact (hb.sub ha).omega
  · intro b x hb
    exact (hb.sub ha).omega.mul (hb.sub ha).millsL
  intro b x hb
  exact (hb.sub ha).omega.mul (hb.sub ha).millsQ

end Selection
