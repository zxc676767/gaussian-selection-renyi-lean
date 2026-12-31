import Orbit11Radius
import GaussianCandidates

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem orbit11_normalize {a b c : ℝ} (hd : 0 < d)
    (haz : c < a) (he : a-b-u*(a-c) = 0) :
    ∃ T η, 0 < T ∧ 0 = η + T*a ∧ -(u*d) = η + T*b ∧ -d = η + T*c := by
  let T := d/(a-c)
  have ht : 0 < T := div_pos hd (sub_pos.mpr haz)
  have h1 : T * (a-c) = d := div_mul_cancel₀ _ (sub_pos.mpr haz).ne'
  refine ⟨T,-(T*a),ht,by ring,?_,by linarith only [h1]⟩
  have h2 : T * (a-b) = u*d := by
    rw [sub_eq_zero.mp he,mul_left_comm,h1]
  linarith only [h2]

namespace Orbit11Root
variable (R : Orbit11Root k l m α h u)
include R

theorem prices (ha : 1 < α) (B : Orbit11Block n k l m) :
    let d := orbit11Radius k l m α h u
    ∃ T η : ℝ, 0 < T ∧ ∀ i, 0 < B.ray u d i →
      B.offsets u d i ≤ 0 ∧ B.offsets u d i = η+T*(B.ray u d i)^(α-1) := by
  intro d
  have hd : 0 < d := (R.scale ha).1
  obtain ⟨hz,hy,hx⟩ := R.shape.ordered hd
  let a := orbit11A k l m u d ^ (α-1)
  let b := orbit11B k l m u d ^ (α-1)
  let c := orbit11C k l m u d ^ (α-1)
  let b' := if l = 0 then a-u*(a-c) else b
  have he : a - b' - u*(a-c) = 0 := by
    by_cases hl : l = 0
    · rw [show b' = a-u*(a-c) from if_pos hl]
      ring
    rw [show b' = b from if_neg hl]
    exact R.triple (Nat.pos_of_ne_zero hl)
  have hca : c < a := Real.rpow_lt_rpow hz.le (hy.trans hx) (sub_pos.mpr ha)
  obtain ⟨T,η,hT,h₁,h₂,h₃⟩ := orbit11_normalize hd hca he
  refine ⟨T,η,hT,?_⟩
  intro i hi
  have hm : i ∈ B.support := by
    rw [← B.ray_support R.shape d,mem_positiveSupport]
    exact hi
  simp only [Orbit11Block.support,Finset.mem_union] at hm
  unfold Orbit11Block.offsets Orbit11Block.ray
  rcases hm with (h|h)|h
  · rw [B.vecA h,B.vecA h]
    exact ⟨le_rfl,h₁⟩
  · have hl : l ≠ 0 := ((Finset.card_pos.mpr ⟨i,h⟩).trans_eq B.cardB).ne'
    rw [B.vecB h,B.vecB h]
    rw [show b' = b from if_neg hl] at h₂
    exact ⟨(neg_lt_zero.mpr (mul_pos R.shape.middle hd)).le,h₂⟩
  rw [B.vecC h,B.vecC h]
  exact ⟨(neg_lt_zero.mpr hd).le,h₃⟩

theorem priced [NeZero n] (ha : 1 < α) (B : Orbit11Block n k l m) :
    let d := orbit11Radius k l m α h u
    PriceSolution α h (B.ray u d) (B.offsets u d) := by
  intro d
  refine ⟨B.ray_law R.shape.left u d,B.ray_entropy R.shape ha (R.scale ha),?_,R.prices ha B,?_⟩
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp (R.shape.left.trans_eq B.cardA.symm)
    exact ⟨i,by rw [Orbit11Block.ray,B.vecA hi]; exact R.shape.score_pos _ _,B.vecA hi⟩
  intro i hi
  have hm : i ∈ B.support := by
    rw [← B.ray_support R.shape d,mem_positiveSupport]
    exact hi
  exact (B.ray_score (B.ray_support R.shape d) u d hm).symm

end Orbit11Root

end Selection
