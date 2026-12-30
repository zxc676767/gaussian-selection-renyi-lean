import ZoneLift

/-! Recover the Bernstein coordinates by coefficient extraction, including
the right endpoint where the fractional change of variable has a pole. -/
noncomputable section
open Polynomial Real Set
namespace Selection

def zoneD (M : ℕ) (P : ℝ[X]) (j : ℕ) : ℝ := P.coeff j / (M.choose j : ℝ)

theorem zone_bern_lift {M : ℕ} {P : ℝ[X]} (hd : P.natDegree ≤ M)
    {w : ℝ} (hw : w < 1) :
    zoneBern M (zoneD M P) w = (1-w)^M * P.eval (w/(1-w)) := by
  have hn := (sub_pos.mpr hw).ne'
  rw [zoneBern,eval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have h : j ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hpos : (0:ℝ) < M.choose j := by exact_mod_cast Nat.choose_pos h
  rw [zoneD,div_pow,show (1-w)^M = (1-w)^(M-j)*(1-w)^j from
    by rw [← pow_add,Nat.sub_add_cancel h]]
  field_simp
  all_goals ring

theorem zone_bern_cos {M N : ℕ} (hd : N ≤ M+1) (a : ℕ → ℝ) (t : ℝ)
    (ht : cos t < 1) :
    zoneCosFit N a t = zoneBern M (zoneD M (zoneLift M N a)) ((1+cos t)/2) := by
  let w := (1+cos t)/2
  have hw : w < 1 := by unfold w;linarith
  have hn := (sub_pos.mpr hw).ne'
  have h : w/(1-w)-1 = (1+w/(1-w))*cos t := by
    field_simp
    unfold w
    ring
  rw [zone_bern_lift (zoneLift_degree hd a) hw,zoneLift_eval h hd,← mul_assoc,← mul_pow]
  rw [show (1-w)*(1+w/(1-w)) = 1 by field_simp,one_pow,one_mul]

theorem zone_cos_eq {s t : ℝ} (h : cos s = cos t) (k : ℕ) :
    cos ((k : ℝ)*s) = cos ((k : ℝ)*t) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using h
  | more i hi hj => rw [zone_cos_step,zone_cos_step i t,hi,hj,h]

theorem zone_bern_repr {M N : ℕ} (hd : N ≤ M+1) (a : ℕ → ℝ) (t : ℝ) :
    zoneCosFit N a t = zoneBern M (zoneD M (zoneLift M N a)) ((1+cos t)/2) := by
  let d := zoneD M (zoneLift M N a)
  have hs : EqOn (fun x => zoneCosFit N a (arccos x))
      (fun x => zoneBern M d ((1+x)/2)) (Ico (-1:ℝ) 1) := by
    intro x hx
    have he := cos_arccos hx.1 hx.2.le
    have hp := zone_bern_cos hd a (arccos x) (he.trans_lt hx.2)
    rwa [he] at hp
  have hf : Continuous (fun x => zoneCosFit N a (arccos x)) := by
    unfold zoneCosFit
    exact continuous_finset_sum _ fun _ _ => continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul Real.continuous_arccos))
  have hg : Continuous (fun x => zoneBern M d ((1+x)/2)) := by
    unfold zoneBern
    exact continuous_finset_sum _ fun _ _ => by fun_prop
  have he := hs.closure hf hg
  rw [closure_Ico (by norm_num : (-1:ℝ) ≠ 1)] at he
  refine Eq.trans ?_ (he (show cos t ∈ Icc (-1:ℝ) 1 from ⟨neg_one_le_cos t,cos_le_one t⟩))
  exact Finset.sum_congr rfl fun i _ => congrArg (a i * ·)
    (zone_cos_eq (cos_arccos (neg_one_le_cos t) (cos_le_one t)).symm i)

end Selection
