import Ball12Product
import Nat12Ball

noncomputable section
open Real
namespace Selection

def Ball12Constants : Prop := ball12Lambda.Valid (1/(2*√π)) ∧
  ball12Nu.Valid (scoreNormalConst/(192*√6))

theorem ball12_den :
    (nat12Den 442368 160:ℝ) = 442368^159*(Nat.factorial 320:ℝ) := by
  rw [nat12Den,show (160:ℕ)-1 = 159 by decide,show 2*(160:ℕ)=320 by decide,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem ball12_pair (p q r s : ℕ) {x : Ball12} {X : ℝ} (h : x.Valid X) :
    (ball12Ratio p q+x*ball12Ratio r s).Valid
      (((p:ℝ)-q+((r:ℝ)-s)*X)/(nat12Den 442368 160:ℝ)) := by
  rw [ball12_den,add_div,mul_comm ((r:ℝ)-s),mul_div_assoc]
  exact (ball12_ratio p q).add (h.mul (ball12_ratio r s))

variable {x y : ℤ}

theorem ball12_ray (hc : Ball12Constants) (hd : min12d ((x:ℝ)/192) ((y:ℝ)/192) ≤ 16) :
    (ball12Ray x y).Valid (min12I ((x:ℝ)/192) ((y:ℝ)/192)) := by
  have h := nat12_ray_error x y hd
  rw [abs_sub_comm] at h
  exact (ball12_pair _ _ _ _ (hc.2.mulZ (2*y-x))).pad h

theorem ball12_edge (hc : Ball12Constants) (hd : min12d ((x:ℝ)/192) ((y:ℝ)/192) ≤ 16) :
    (ball12Edge x y).Valid (tri8Weight ((x:ℝ)/192) ((y:ℝ)/192)) := by
  have h := nat12_end_error x y hd
  rw [abs_sub_comm] at h
  have he := min12_edge_kernel ((x:ℝ)/192) ((y:ℝ)/192) 1
  rw [mul_one,mul_one] at he
  rw [he]
  exact hc.1.mul ((ball12_pair _ _ _ _ (hc.2.mulZ (2*y-x))).pad h)

theorem ball12_prob (hc : Ball12Constants) (hd : min12d ((x:ℝ)/192) ((y:ℝ)/192) ≤ 16) :
    (ball12P x y).Valid (tri8Prob ((x:ℝ)/192) ((y:ℝ)/192)) := by
  rw [min12_node_equality,show ∀ z : ℝ, z/(2*√π) = 1/(2*√π)*z by intro z; ring]
  have hg := hd
  rw [min12_d_symm] at hg
  exact ball12_third.add (hc.1.mul (((ball12_x x).mul (ball12_ray hc hd)).add
    ((ball12_x y).mul (ball12_ray hc hg))))

end Selection
