import Nat12Den

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {A c D a b σ F T O F' T' O' R R' n : ℝ}

set_option maxHeartbeats 850000 in
theorem nat12_row_step
    (hn : 0 ≤ n) (ha : D*A = -a) (hb : D*(A-c^2/2) = -b)
    (hr : R' = D*(2*n+3)*(2*n+2)*R)
    (hf : 2*R*F = σ*(2*n+1)*F') (ht : R*T = σ*c*scoreNormalConst*T')
    (ho : R*O = σ*c*scoreNormalConst*O') :
    2*R'*(F*A/(n+1)) = -σ*(2*(n+1)+1)*(2*a*(2*n+1)*F') ∧
    R'*(T*(A-c^2/2)/(n+1)) = -σ*c*scoreNormalConst*(2*b*(2*n+3)*T') ∧
    R'*((2*A*O+T*(A-c^2/2)/(n+1))/(2*n+3)) =
      -σ*c*scoreNormalConst*(4*(n+1)*a*O'+2*b*T') := by
  have hn' : 0 < n+1 := by positivity
  have hm : 0 < 2*n+3 := by positivity
  rw [hr]
  refine ⟨?_,?_,?_⟩
  · calc
      _ = 2*(2*n+3)*(D*A)*(2*R*F) := by rw [←mul_div_assoc,div_eq_iff hn'.ne'];ring
      _ = _ := by rw [ha,hf];ring
  · calc
      _ = 2*(2*n+3)*(D*(A-c^2/2))*(R*T) := by rw [←mul_div_assoc,div_eq_iff hn'.ne'];ring
      _ = _ := by rw [hb,ht];ring
  calc
    _ = 4*(n+1)*(D*A)*(R*O)+2*(D*(A-c^2/2))*(R*T) := by field_simp;ring
    _ = _ := by rw [ha,hb,ho,ht];ring

theorem nat12_row_fields (D a b j : ℕ) (s : Nat12State) :
    (nat12Step D a b j s).f = 2*a*(2*j+1)*s.f ∧
    (nat12Step D a b j s).g = 2*b*(2*j+1+2)*s.g ∧
    (nat12Step D a b j s).h = 4*(j+1)*a*s.h+2*b*s.g := by
  unfold nat12Step
  dsimp only
  split <;> exact ⟨rfl,rfl,rfl⟩

variable {D' a' b' : ℕ}

set_option maxHeartbeats 1000000 in
theorem nat12_row (ha : (D':ℝ)*A = -(a':ℝ))
    (hb : (D':ℝ)*(A-c^2/2) = -(b':ℝ)) (j : ℕ) :
    2*(nat12RowDen D' j:ℝ)*min12Even A j =
      (-1:ℝ)^j*(2*(j:ℝ)+1)*((nat12Run D' a' b' j).f:ℝ) ∧
    (nat12RowDen D' j:ℝ)*min12Source A c j =
      (-1:ℝ)^j*c*scoreNormalConst*((nat12Run D' a' b' j).g:ℝ) ∧
    (nat12RowDen D' j:ℝ)*min12Odd A c j =
      (-1:ℝ)^j*c*scoreNormalConst*((nat12Run D' a' b' j).h:ℝ) := by
  induction j with
  | zero =>
    obtain ⟨hE,hO,hT⟩ := min12_coeff_zero A c
    rw [hE,hO,hT]
    norm_num [nat12RowDen,nat12Run]
  | succ j ih =>
    obtain ⟨hE,hT,hO⟩ := min12_coeff_next A c j
    obtain ⟨hf,hg,hh⟩ := nat12_row_fields D' a' b' j (nat12Run D' a' b' j)
    have hu := nat12_row_step (Nat.cast_nonneg j) ha hb (nat12_row_den D' j)
      ih.1 ih.2.1 ih.2.2
    rw [nat12Run,hf,hg,hh,hE,hO,hT,pow_succ,mul_neg_one]
    push_cast
    rw [show 2*(j:ℝ)+1+2 = 2*j+3 by ring]
    exact hu

end Selection
