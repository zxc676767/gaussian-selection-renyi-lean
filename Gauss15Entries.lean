import Gauss15Pack
import Gauss15Zone

noncomputable section
open Set
namespace Selection

theorem gauss15_g_reg (a b : Form15) :
    Regular15 tube15 (fun p => gauss15G (a p) (b p)) :=
  gauss15_edge_reg (b-a) (-a) tube15

theorem gauss15_v_reg (t : ℝ) (a b : Form15)
    (hs : ∀ p ∈ tube15, Gauss15Safe (a p) (b p)) :
    Regular15 tube15 (fun p => gauss15V t (a p) (b p)) := by
  have e := gauss15_edge_reg a b tube15
  have f := gauss15_edge_reg b a tube15
  have g := gauss15_g_reg a b
  have k := ((e.mul f).add (f.mul g)).add (g.mul e)
  exact ((regular15_const t tube15).mul k).mul (gauss15_u_reg (t-1) tube15_open hs)

theorem gauss15_safeA (h : Gauss15Nonzero) :
    ∀ p ∈ tube15, Gauss15Safe (ties15X p) (ties15Z p) :=
  fun _ hp => gauss15_safe h (gauss15_zones hp).1

theorem gauss15_safeB (h : Gauss15Nonzero) :
    ∀ p ∈ tube15, Gauss15Safe ((-ties15X) p) (ties15Y p) :=
  fun _ hp => gauss15_safe h (gauss15_zones hp).2.1

theorem gauss15_safeC (h : Gauss15Nonzero) :
    ∀ p ∈ tube15, Gauss15Safe ((-ties15Z) p) ((-ties15Y) p) :=
  fun _ hp => gauss15_safe h (gauss15_zones hp).2.2

theorem gauss15_three {f g k : Space15 → ℂ} (hf : Regular15 tube15 f)
    (hg : Regular15 tube15 g) (hk : Regular15 tube15 k) :
    ∀ i : Fin 3, Regular15 tube15 (fun p => ![f p,g p,k p] i) := by
  intro i
  fin_cases i
  · exact hf
  · exact hg
  · exact hk

set_option maxHeartbeats 500000 in
theorem gauss15_entries (t : ℝ) (h : Gauss15Nonzero) :
    Entries15 tube15 (gauss15Pack t) := by
  have ua := gauss15_u_reg t tube15_open (gauss15_safeA h)
  have ub := gauss15_u_reg t tube15_open (gauss15_safeB h)
  have uc := gauss15_u_reg t tube15_open (gauss15_safeC h)
  have hu := gauss15_three ua ub uc
  have hg := gauss15_three (gauss15_g_reg ties15X ties15Z)
    (gauss15_g_reg (-ties15X) ties15Y) (gauss15_g_reg (-ties15Z) (-ties15Y))
  have hd := gauss15_three (gauss15_v_reg t _ _ (gauss15_safeA h))
    (gauss15_v_reg t _ _ (gauss15_safeB h)) (gauss15_v_reg t _ _ (gauss15_safeC h))
  have hx (p : Space15) : ties15X p = p.1 := rfl
  have hy (p : Space15) : ties15Y p = p.2 := rfl
  have hz (p : Space15) : ties15Z p = p.1+p.2 := rfl
  simp only [ContinuousLinearMap.neg_apply,hx,hy,hz] at hu hg hd
  constructor
  · exact hu
  · exact hg
  exact hd

end Selection