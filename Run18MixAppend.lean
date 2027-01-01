import Run18MixInject
import Run18MixGroup

/-! The two groups may start on alphabets of different sizes. -/
noncomputable section
open Set Real
namespace Selection

variable {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ} {b : ℝ}

theorem mix18_append_law (hp : Law p) (hq : Law q) :
    Law (Fin.append p (0 : Fin n → ℝ)) ∧ Law (Fin.append (0 : Fin m → ℝ) q) ∧
    Disjoint (positiveSupport (Fin.append p (0 : Fin n → ℝ)))
      (positiveSupport (Fin.append (0 : Fin m → ℝ) q)) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_)
    · simpa only [Fin.append_left] using hp.1 i
    simp
  · rw [Fin.sum_univ_add];simp [hp.2]
  · refine Fin.addCases (fun i => ?_) (fun j => ?_)
    · simp
    simpa only [Fin.append_right] using hq.1 j
  · rw [Fin.sum_univ_add];simp [hq.2]
  apply Finset.disjoint_left.mpr
  intro k
  induction k using Fin.addCases <;> simp [mem_positiveSupport]

theorem mix18_append_id (p : Fin m → ℝ) (q : Fin n → ℝ) (b : ℝ) :
    Fin.append (fun i => b*p i) (fun j => (1-b)*q j) =
      mix18P b (Fin.append p 0) (Fin.append 0 q) := by
  funext k
  induction k using Fin.addCases <;> simp [mix18P]

local instance (u v : ℕ) [NeZero u] : NeZero (u+v) :=
  ⟨Nat.ne_of_gt (Nat.add_pos_left (NeZero.pos u) v)⟩

variable [NeZero m] [NeZero n]

theorem mix18_append_width (hp : Law p) (hq : Law q) :
    gaussianWidth (Fin.append p (0 : Fin n → ℝ)) = gaussianWidth p ∧
    gaussianWidth (Fin.append (0 : Fin m → ℝ) q) = gaussianWidth q := by
  obtain ⟨hu,hv,_⟩ := mix18_append_law hp hq
  have he : Function.Injective (Fin.natAdd m : Fin n → Fin (m+n)) := by
    intro i j h
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val h)
  constructor
  · refine mix18_padding (e := Fin.castAdd n) (fun i j h => Fin.castAdd_inj.mp h) hp hu ?_ ?_
    · intro k
      induction k using Fin.addCases with
      | left i => exact fun _ => ⟨i,rfl⟩
      | right j => simp
    intro d
    rw [Fin.sum_univ_add];simp
  refine mix18_padding he hq hv ?_ ?_
  · intro k
    induction k using Fin.addCases with
    | left i => simp
    | right j => exact fun _ => ⟨j,rfl⟩
  intro d
  rw [Fin.sum_univ_add];simp

theorem mix18_append (hp : Law p) (hq : Law q) (hb : b ∈ Ioo (0:ℝ) 1) :
    gaussianWidth (Fin.append (fun i => b*p i) (fun j => (1-b)*q j)) ≤
      b * gaussianWidth p + (1-b) * gaussianWidth q + √2 * bin18G b := by
  obtain ⟨hu,hv,hd⟩ := mix18_append_law hp hq
  obtain ⟨ha,hc⟩ := mix18_append_width hp hq
  have hh := mix18_group hu hv hd hb
  rw [ha,hc,←mix18_append_id] at hh
  exact hh

end Selection
