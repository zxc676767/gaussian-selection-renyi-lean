import Quad10Core
import Arc10BoxJ

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def Arc10Check (p h k u : ℤ) : Prop :=
  let g := arc10BoxJ (arc10Unit p) (arc10Unit h) (arc10Unit k)
  (g (arc10Unit u)).2 < 0 ∧ 0 < (g (arc10Unit u + cert8BoxRat 1 100)).1 ∧
    (g (arc10Unit h)).2 < (g (arc10Unit u)).1

instance arc10_check_dec (p h k u : ℤ) : Decidable (Arc10Check p h k u) := by
  unfold Arc10Check
  dsimp only
  infer_instance

def Arc10Point (p h k u : ℝ) : Prop :=
  arc10J p h k u < 0 ∧ 0 < arc10J p h k (u+0.01) ∧ arc10J p h k h < arc10J p h k u

theorem arc10_point {p h k u : ℤ} (ht : Arc10Check p h k u) :
    Arc10Point (p/1000) (h/1000) (k/1000) (u/1000) := by
  have hp (t : ℤ) : Cert8In (arc10Unit t) ((t:ℝ)/1000) := by
    simpa [arc10Unit] using cert8_box_rat t 1000 (by decide)
  have hd : Cert8In (cert8BoxRat 1 100) 0.01 := by
    convert cert8_box_rat 1 100 (by decide) using 1
    norm_num
  have hg := arc10_j (hp p) (hp h) (hp k) (hp u)
  exact ⟨arc10_less hg cert8_box_zero ht.1,arc10_less cert8_box_zero
    (arc10_j (hp p) (hp h) (hp k) ((hp u).add hd)) ht.2.1,
    arc10_less (arc10_j (hp p) (hp h) (hp k) (hp h)) hg ht.2.2⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048

theorem arc10_p00 : Arc10Point 0.9 1.34 2.09 (-0.841) := by
  have ht : Arc10Check 900 1340 2090 (-841) := by decide +kernel
  convert arc10_point ht using 1 <;> norm_num

end Selection
