import GaussianBoxes
import Winner
import Mathlib.Tactic.FieldSimp

/-! Boxes along the diagonal give a linear lower bound for the probability
of a near tie of two active coordinates. Only one-dimensional density
positivity on compact intervals and independence enter the bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Selection
variable {n : ℕ} {i j k : Fin n} {p c : Fin n → ℝ}

def stripLo (i j : Fin n) (u t : ℝ) (l : Fin n) :=
  if l = i then u+t/2 else if l = j then u else -1

def stripHi (i j : Fin n) (u t : ℝ) (l : Fin n) :=
  if l = i then u+t else if l = j then u+t/2 else 0

def stripBox (c : Fin n → ℝ) (i j : Fin n) (u t : ℝ) : Set (Fin n → ℝ) :=
  univ.pi fun l => Ioo (stripLo i j u t l - c l) (stripHi i j u t l - c l)

theorem strip_measurable (c : Fin n → ℝ) (i j : Fin n) (u t : ℝ) :
    MeasurableSet (stripBox c i j u t) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem strip_probability (c : Fin n → ℝ) (hij : i ≠ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ u t : ℝ, 0 ≤ u → 0 < t → u+t ≤ 1 →
      C*t^2 ≤ (gaussianSpace n (stripBox c i j u t)).toReal := by
  obtain ⟨D,hd,h⟩ := common_box_bound c
  refine ⟨(∏ l, D l)/4, div_pos (Finset.prod_pos (fun l _ => hd l)) (by norm_num), ?_⟩
  intro u t hu ht hut
  rw [stripBox, gaussian_box_mass]
  have hf (l : Fin n) :
      D l * (if l = i then t/2 else 1) * (if l = j then t/2 else 1) ≤
      (gaussianReal 0 1 (Ioo (stripLo i j u t l - c l) (stripHi i j u t l - c l))).toReal := by
    have h₁ := h l (stripLo i j u t l) (stripHi i j u t l)
      (by unfold stripLo; split_ifs <;> linarith)
      (by unfold stripLo stripHi; split_ifs <;> linarith)
      (by unfold stripHi; split_ifs <;> linarith)
    refine le_trans (le_of_eq ?_) h₁
    by_cases hi : l = i
    · subst l
      simp only [stripLo, stripHi, if_pos rfl, if_true, if_neg hij]
      ring
    unfold stripLo stripHi
    simp only [if_neg hi]
    split <;> ring
  have hw := Finset.prod_le_prod (s := Finset.univ)
    (fun l _ => by have := hd l; split_ifs <;> positivity) (fun l _ => hf l)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hw
  simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true] at hw
  exact (le_of_eq (by ring)).trans hw


theorem strip_bounds {u t : ℝ} {x : Fin n → ℝ} (hx : x ∈ stripBox c i j u t) (l : Fin n) :
    stripLo i j u t l < x l + c l ∧ x l + c l < stripHi i j u t l := by
  have ha := mem_univ_pi.mp hx l
  exact ⟨sub_lt_iff_lt_add.mp ha.1, lt_sub_iff_add_lt.mp ha.2⟩

theorem strip_i {u t : ℝ} {x : Fin n → ℝ} (hx : x ∈ stripBox c i j u t) :
    u + t/2 < x i + c i ∧ x i + c i < u + t := by
  simpa [stripLo, stripHi] using strip_bounds hx i

variable [NeZero n]

theorem strip_winner (hi : 0 < p i) (hij : i ≠ j) {u t : ℝ} (hu : 0 ≤ u)
    {x : Fin n → ℝ} (hx : x ∈ stripBox c i j u t) :
    rule p (fun l y => y l) c x = i ∧
    -(max (c j - c i) 0 + t) ≤ x j - x i := by
  have hxi := strip_i hx
  have hxj := strip_bounds hx j
  simp only [stripLo, stripHi, if_neg (Ne.symm hij), if_pos rfl, if_true] at hxj
  constructor
  · apply champ_eq_iff.mpr
    refine Or.inl ⟨hi, ?_⟩
    intro l _ hli
    have hl := (strip_bounds hx l).2
    simp only [stripHi, if_neg hli] at hl
    change x l + c l < x i + c i
    split at hl <;> linarith
  linarith [le_max_left (c j-c i) (0:ℝ)]

