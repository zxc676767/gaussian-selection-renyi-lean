import Orbit11Arc
import MinPricingUnique

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} [NeZero n] {α h u d w e : ℝ} {v : Fin n → ℝ}
namespace Orbit11Block
variable (B : Orbit11Block n k l m)

theorem ray_inj (H : Orbit11Shape k l m u) (J : Orbit11Shape k l m w)
    (hd : 0 < d) (he : B.ray u d = B.ray w e) :
    d = e ∧ (0 < l → u = w) := by
  have hn := B.realized J e
  rw [← he] at hn
  obtain ⟨a,ha⟩ := gaussian_price_unique (B.ray_law H.left u d) (B.realized H d) hn
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (H.left.trans_eq B.cardA.symm)
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (H.right.trans_eq B.cardC.symm)
  have hi' : 0 < B.ray u d i := by rw [ray,B.vecA hi]; exact H.score_pos _ _
  have hr' : 0 < B.ray u d r := by rw [ray,B.vecC hr]; exact H.score_pos _ _
  have h₁ := ha i hi'
  have h₃ := ha r hr'
  simp only [offsets,B.vecA hi,B.vecC hr] at h₁ h₃
  have hde : d = e := by linarith only [h₁,h₃]
  refine ⟨hde,fun hl => ?_⟩
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (hl.trans_eq B.cardB.symm)
  have hj' : 0 < B.ray u d j := by rw [ray,B.vecB hj]; exact H.score_pos _ _
  have h₂ := ha j hj'
  simp only [offsets,B.vecB hj,← hde] at h₂
  exact mul_right_cancel₀ hd.ne' (show u*d = w*d by linarith only [h₁,h₂])

theorem forced (H : Orbit11Shape k l m u) (hl : 0 < l)
    (hs : PriceSolution α h (B.ray u d) v) :
    (orbit11A k l m u d)^(α-1) - (orbit11B k l m u d)^(α-1) -
      u * ((orbit11A k l m u d)^(α-1) - (orbit11C k l m u d)^(α-1)) = 0 := by
  obtain ⟨a,ha⟩ := gaussian_price_unique hs.law (B.realized H d) hs.realized
  obtain ⟨T,η,hT,hp⟩ := hs.price
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (H.left.trans_eq B.cardA.symm)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (hl.trans_eq B.cardB.symm)
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (H.right.trans_eq B.cardC.symm)
  have hc (t : Fin n) (ht : 0 < B.ray u d t) :
      B.offsets u d t = η+T*(B.ray u d t)^(α-1)+a := by
    rw [ha t ht,(hp t ht).2]
  have h₁ := hc i (by rw [ray,B.vecA hi]; exact H.score_pos _ _)
  have h₂ := hc j (by rw [ray,B.vecB hj]; exact H.score_pos _ _)
  have h₃ := hc r (by rw [ray,B.vecC hr]; exact H.score_pos _ _)
  simp only [offsets,ray,B.vecA hi,B.vecB hj,B.vecC hr] at h₁ h₂ h₃
  apply mul_left_cancel₀ hT.ne'
  rw [mul_zero]
  linear_combination (u-1)*h₁ + h₂ - u*h₃

end Orbit11Block

end Selection
