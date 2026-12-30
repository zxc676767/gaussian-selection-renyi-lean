import ProfileShape
import ProfilePrefix

/-! All the shape statements used by the nonregular diagonal test follow
from one differential estimate on the original score on a bounded region. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {x y p q β Λ C W p₀ : ℝ}

theorem profile_criterion (hu : Law u) (hx : 0 < x) (hy : 0 < y) (hp : 0 < p) (hq : 0 < q)
    (hβ : 0 < β) (hW : 1 ≤ W)
    (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q)
    (hx' : β*x = Λ*(exp (β*p)-1)) (hy' : β*y = Λ*(1-exp (-(β*q))))
    (hc : ∀ s ∈ Icc 0 (x+y), deriv (gaussianM u c) s < C)
    (hb : profileBound (gaussianM u c) C β W p₀ (x+y)) :
    let M := gaussianM u c
    let a := backMap u c x
    let f := scoreCurve u c β x a
    let D := fun t => f t * (β - deriv M (a t) / (M (a t))^2)
    let L := Λ*M x
    1 < L ∧ L < f (-p) ∧ β*(M 0)^2 < deriv M 0 ∧
      (p ≤ p₀ → ConvexOn ℝ (Icc (-p) 0) f) ∧
      ∃ z P : ℝ, 0 ≤ z ∧ z ≤ q ∧ 0 < P ∧ f z = L ∧
        (∀ t ∈ Icc 0 z, f t ≤ L ∧ D t ≤ P) ∧
        (∀ t ∈ Icc z q, L ≤ f t ∧ P ≤ W*D t) := by
  intro M a f D L
  have hS : 0 < M x := gaussianM_pos hu c _
  let g := fun t => β - deriv M (a t) / (M (a t))^2
  have ha0 : a (-p) = 0 := backMap_at hu c x _ _ (by
    rw [logGap_zero _ (gaussianJ_pos hu c 0),hl,neg_add_cancel])
  have ha1 : a 0 = x := backMap_at hu c x _ _ (by rw [zero_add])
  have ha2 : a q = x+y := backMap_at hu c x _ _ (by linarith only [hr])
  have hdiff (t : ℝ) (h : t ∈ Icc (-p) q) :
      HasDerivAt a (f t * exp (-(β*t)) / M x) t ∧ HasDerivAt f (f t * g t) t :=
    scoreCurve_back hu c β x a t (backMap_deriv hu c hx hy hl hr t h)
  have h0 : f 0 = 1 := by
    change M x * exp (β*0) / M (a 0) = 1
    rw [ha1,mul_zero,exp_zero,mul_one,div_self hS.ne']
  have hpos (t : ℝ) : 0 < f t :=
    div_pos (mul_pos hS (exp_pos _)) (gaussianM_pos hu c _)
  obtain ⟨hg,hgu,hd⟩ := profile_low_rate hu hc hx hy hl hr hb
  obtain ⟨hm,hB,ht,hw⟩ := profile_shape (g := g) hp hq hβ hS hW h0 hx' hy' ha0 ha1 ha2
    (fun t h => (hdiff t h).1) (fun t _ => hpos t) (fun t h => (hdiff t h).2) hg hgu hd
  unfold g at ht
  rw [ha0] at ht
  exact ⟨hm,hB,(lt_div_iff₀ (sq_pos_of_pos (gaussianM_pos hu c 0))).mp (sub_neg.mp ht),
    profile_prefix_convex hu hx hy hq hβ hc hl hr ht hb,hw⟩

end Selection
