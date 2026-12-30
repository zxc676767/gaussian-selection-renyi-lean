import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Concave clipping at two supporting prices. Neither uniqueness of the
maximizers nor an ordering of the two slopes is required. -/
namespace Selection

theorem mix9_clip_peak {S : Set ℝ} {g : ℝ → ℝ} {a : ℝ}
    (hg : ConcaveOn ℝ S g) (ha : a ∈ S) (hc : ∀ t ∈ S, g t ≤ g a) :
    ConcaveOn ℝ S (fun x => g (max x a)) ∧
    ConcaveOn ℝ S (fun x => g (min x a)) ∧
    MonotoneOn (fun x => g (min x a)) S := by
  have hmax {x : ℝ} (hx : x ∈ S) : max x a ∈ S := by
    rcases max_choice x a with h|h
    · rwa [h]
    rwa [h]
  have hmin {x : ℝ} (hx : x ∈ S) : min x a ∈ S := by
    rcases min_choice x a with h|h
    · rwa [h]
    rwa [h]
  have hr {x t : ℝ} (hx : x ∈ S) (ht : t ∈ S) (hxt : x ≤ t) :
      g t ≤ g (max x a) := by
    rcases le_or_gt x a with h|h
    · rw [max_eq_right h]
      exact hc t ht
    rw [max_eq_left h.le]
    exact hg.right_le_of_le_left'' ha ht h hxt (hc x hx)
  have hl {x t : ℝ} (hx : x ∈ S) (ht : t ∈ S) (htx : t ≤ x) :
      g t ≤ g (min x a) := by
    rcases le_or_gt a x with h|h
    · rw [min_eq_right h]
      exact hc t ht
    rw [min_eq_left h.le]
    exact hg.left_le_of_le_right'' ht ha htx h (hc x hx)
  refine ⟨⟨hg.1,?_⟩,⟨hg.1,?_⟩,?_⟩
  · intro x hx y hy u v hu hv he
    apply (hg.2 (hmax hx) (hmax hy) hu hv he).trans
    apply hr (hg.1 hx hy hu hv he) (hg.1 (hmax hx) (hmax hy) hu hv he)
    simp only [smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hv)
  · intro x hx y hy u v hu hv he
    apply (hg.2 (hmin hx) (hmin hy) hu hv he).trans
    apply hl (hg.1 hx hy hu hv he) (hg.1 (hmin hx) (hmin hy) hu hv he)
    simp only [smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hv)
  intro x hx y hy hxy
  exact hl hy (hmin hx) ((min_le_left _ _).trans hxy)

theorem mix9_clip_tilt {S : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ S f) (r : ℝ) :
    ConcaveOn ℝ S (fun x => f x - r*x) := by
  refine ⟨hf.1,?_⟩
  intro x hx y hy u v hu hv he
  have h := hf.2 hx hy hu hv he
  simp only [smul_eq_mul] at h ⊢
  linarith only [h]

theorem mix9_clip {S : Set ℝ} {f : ℝ → ℝ} {a b A B : ℝ}
    (hf : ConcaveOn ℝ S f) (hm : MonotoneOn f S) (ha : a ∈ S) (hb : b ∈ S)
    (hA : 0 ≤ A) (h1 : ∀ z ∈ S, f z - A*z ≤ f a - A*a)
    (h2 : ∀ z ∈ S, f z - B*z ≤ f b - B*b) :
    ConcaveOn ℝ S (fun z => f z + ((f (max z a) - A*(max z a-z)) -
      (f (max z b) - B*(max z b-z)))) ∧
    MonotoneOn (fun z => f z + ((f (max z a) - A*(max z a-z)) -
      (f (max z b) - B*(max z b-z)))) S := by
  let L := fun t => f t - A*t
  let R := fun t => f t - B*t
  have hl : ConcaveOn ℝ S (fun z => L (max z a)) :=
    (mix9_clip_peak (mix9_clip_tilt hf A) ha h1).1
  have hr : ConcaveOn ℝ S (fun z => R (min z b)) ∧
      MonotoneOn (fun z => R (min z b)) S :=
    (mix9_clip_peak (mix9_clip_tilt hf B) hb h2).2
  have heq : (fun z => f z + ((f (max z a) - A*(max z a-z)) -
      (f (max z b) - B*(max z b-z)))) =
      fun z => L (max z a) + A*z + R (min z b) - R b := by
    funext z
    unfold L R
    rcases le_total z b with h|h
    · rw [min_eq_left h,max_eq_right h]
      ring
    rw [min_eq_right h,max_eq_left h]
    ring
  rw [heq]
  refine ⟨⟨hf.1,?_⟩,?_⟩
  · intro x hx y hy u v hu hv he
    have h3 := hl.2 hx hy hu hv he
    have h4 := hr.1.2 hx hy hu hv he
    simp only [smul_eq_mul] at h3 h4 ⊢
    linarith only [h3,h4,congrArg (fun w => w * R b) he]
  have he (x : ℝ) : L (max x a) + A*x = f (max x a) + A*(min x a-a) := by
    unfold L
    rcases le_total x a with h|h
    · rw [min_eq_left h,max_eq_right h]
      ring
    rw [min_eq_right h,max_eq_left h]
    ring
  have hmax {x : ℝ} (hx : x ∈ S) : max x a ∈ S := by
    rcases max_choice x a with h|h
    · rwa [h]
    rwa [h]
  intro x hx y hy hxy
  dsimp only
  rw [he x,he y]
  exact sub_le_sub_right (add_le_add
    (add_le_add (hm (hmax hx) (hmax hy) (max_le_max hxy le_rfl))
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_min hxy le_rfl) a) hA))
    (hr.2 hx hy hxy)) _

end Selection
