import D17Entire
import D17Pack
import Gauss15Entries

noncomputable section
open Set
namespace Selection

set_option maxHeartbeats 600000 in
theorem d17_deriv_reg (a b : Form15) :
    Regular15 tube15 (fun p => d17G (a p) (b p)) := by
  refine ⟨(d17_G_cont.comp (a.continuous.prod_mk b.continuous)).continuousOn, fun v p => ?_⟩
  simp only [line15_map]
  exact (d17_entire (a p) (b p) (a v) (b v)).differentiableOn

theorem d17_g_reg (a b : Form15) : Regular15 tube15 (fun p => d17Opp (a p) (b p)) :=
  (d17_deriv_reg (-a) (b-a)).mul (d17_deriv_reg (-b) (a-b))

theorem d17_v_reg (t : ℝ) (a b : Form15)
    (hs : ∀ p ∈ tube15, Gauss15Safe (a p) (b p)) :
    Regular15 tube15 (fun p => d17V t (a p) (b p)) :=
  ((regular15_const t tube15).mul ((d17_g_reg a b).mul (d17_deriv_reg a b))).mul
    (gauss15_u_reg (t-1) tube15_open hs)

set_option maxHeartbeats 500000 in
theorem d17_entries (t : ℝ) (h : Gauss15Nonzero) :
    Entries15 tube15 (d17Pack t) := by
  have ua := gauss15_u_reg t tube15_open (gauss15_safeA h)
  have ub := gauss15_u_reg t tube15_open (gauss15_safeB h)
  have uc := gauss15_u_reg t tube15_open (gauss15_safeC h)
  have hu := gauss15_three ua ub uc
  have hg := gauss15_three (d17_g_reg ties15X ties15Z)
    (d17_g_reg (-ties15X) ties15Y) (d17_g_reg (-ties15Z) (-ties15Y))
  have hd := gauss15_three (d17_v_reg t _ _ (gauss15_safeA h))
    (d17_v_reg t _ _ (gauss15_safeB h)) (d17_v_reg t _ _ (gauss15_safeC h))
  have hx (p : Space15) : ties15X p = p.1 := rfl
  have hy (p : Space15) : ties15Y p = p.2 := rfl
  have hz (p : Space15) : ties15Z p = p.1+p.2 := rfl
  simp only [ContinuousLinearMap.neg_apply,hx,hy,hz] at hu hg hd
  constructor
  · exact hu
  · exact hg
  exact hd

end Selection