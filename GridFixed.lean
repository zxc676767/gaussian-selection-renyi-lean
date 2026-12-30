import GridPanel

/-! A direct finite formula for the reference distribution, on the
entire real line. At a rate jump the two adjacent powers match because
the left factor is the right factor times Φ(cut)^(new rate - old rate). -/
noncomputable section
open Real Set
namespace Selection

def gridFixedRows : List (ℝ × ℝ) :=
  [(-2/1,3389/1000),(-7/4,3409/1000),(-3/2,3431/1000),(-5/4,1727/500),
   (-1/1,1739/500),(-3/4,3503/1000),(-1/2,3529/1000),(-1/4,711/200),
   (0/1,3581/1000),(1/4,1803/500),(1/2,363/100),(3/4,913/250),
   (1/1,459/125),(5/4,369/100),(3/2,741/200),(7/4,1859/500),
   (2/1,3729/1000),(9/4,1869/500),(5/2,749/200),(11/4,3751/1000),(3/1,751/200)]

def gridFixedFold (r : ℝ → ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [] => r
  | (a,q)::xs => gridFixedFold (gridLift r a q) xs

def GridFixedOrdered (u p : ℝ) : List (ℝ × ℝ) → Prop
  | [] => True
  | (a,q)::xs => u ≤ a ∧ p ≤ q ∧ GridFixedOrdered a q xs

def gridFixedFactor (p : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 1
  | (a,q)::xs => gridFixedFactor q xs * (gaussianPhi a)^(q-p)

def gridFixedPower (p : ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], t => (gaussianPhi t)^p
  | (a,q)::xs, t => if a < t then gridFixedPower q xs t
    else gridFixedFactor p ((a,q)::xs) * (gaussianPhi t)^p

def gridFixedG := gridFixedPower 3 gridFixedRows

theorem grid_fixed_rate : gridRate = gridFixedFold (fun _ => 3) gridFixedRows := by rfl

set_option maxHeartbeats 1000000 in
theorem grid_fixed_ordered : GridFixedOrdered (-2) 3 gridFixedRows := by
  norm_num [gridFixedRows,GridFixedOrdered]

variable {u p : ℝ} {r : ℝ → ℝ} {xs : List (ℝ × ℝ)}

theorem grid_fixed_at (h : GridFixedOrdered u p xs) :
    gridFixedPower p xs u = gridFixedFactor p xs * (gaussianPhi u)^p := by
  cases xs with
  | nil => simp [gridFixedPower,gridFixedFactor]
  | cons v vs =>
    obtain ⟨a,q⟩ := v
    rw [GridFixedOrdered] at h
    rw [gridFixedPower,if_neg (not_lt.mpr h.1)]

theorem grid_fixed_unchanged (h : GridFixedOrdered u p xs) (r : ℝ → ℝ) {t : ℝ} (ht : t < u) :
    gridFixedFold r xs t = r t := by
  induction xs generalizing u p r with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨a,q⟩ := v
    rw [GridFixedOrdered] at h
    have hta := ht.trans_le h.1
    rw [gridFixedFold,ih h.2.2 _ hta,gridLift,if_neg hta.not_le]

theorem grid_fixed_ge (xs : List (ℝ × ℝ)) (r : ℝ → ℝ) (t : ℝ) :
    r t ≤ gridFixedFold r xs t := by
  induction xs generalizing r with
  | nil => exact le_rfl
  | cons v vs ih =>
    obtain ⟨a,q⟩ := v
    rw [gridFixedFold]
    apply le_trans _ (ih (gridLift r a q))
    unfold gridLift
    split
    · exact le_max_left _ _
    exact le_rfl

theorem grid_fixed_rpow (c a : ℝ) : tiltR c a = (gaussianPhi a)^c := by
  rw [rpow_def_of_pos (gaussianPhi_pos a),mul_comm,tiltR]

theorem grid_fixed_formula (h : GridFixedOrdered u p xs)
    (hr : MomentZoneRate (gridFixedFold r xs)) (hl : ∀ s, u ≤ s → r s = p)
    (t : ℝ) (ht : ∀ s, t < s → r s = p) :
    momentZoneG (gridFixedFold r xs) t = gridFixedPower p xs t := by
  induction xs generalizing u p r t with
  | nil =>
    rw [gridFixedPower,← grid_fixed_rpow]
    exact momentZoneG_final hr (fun s hs => ht s hs)
  | cons v vs ih =>
    obtain ⟨a,q⟩ := v
    rw [GridFixedOrdered] at h
    rw [gridFixedFold] at hr ⊢
    have hb (s : ℝ) (has : a ≤ s) : gridLift r a q s = q := by
      rw [gridLift,if_pos has,hl s (h.1.trans has),max_eq_right h.2.1]
    have hh := ih h.2.2 hr hb
    rw [gridFixedPower]
    split
    · rename_i ha
      exact hh t (fun s hs => hb s (ha.trans hs).le)
    rename_i ha
    have he := hh a (fun s hs => hb s hs.le)
    rw [grid_fixed_at h.2.2] at he
    have hu : p ≤ gridFixedFold (gridLift r a q) vs a := by
      refine le_trans ?_ (grid_fixed_ge vs _ _)
      rw [hb a le_rfl]
      exact h.2.1
    have hf (s : ℝ) (hs : s ∈ Ioo t a) : gridFixedFold (gridLift r a q) vs s = p := by
      rw [grid_fixed_unchanged h.2.2 _ hs.2,gridLift,if_neg hs.2.not_le,ht s hs.1]
    have hv := (momentZoneG_piece hr (le_of_not_gt ha) hu hf).2.2
    rw [hv,he,grid_fixed_rpow,grid_fixed_rpow,gridFixedFactor,
      Real.rpow_sub (gaussianPhi_pos _),mul_div_assoc]

theorem grid_fixed_G (t : ℝ) : momentZoneG gridRate t = gridFixedG t := by
  have hr := gridRate_valid
  rw [grid_fixed_rate] at hr ⊢
  exact grid_fixed_formula grid_fixed_ordered hr (fun _ _ => rfl) t (fun _ _ => rfl)

end Selection
