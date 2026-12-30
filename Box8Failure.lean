import Unif8Two
import Gap8Five

noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h x : ℝ}

theorem box8_cubic {β m d v : ℝ} (hm : 0 < m) (hv : v ≤ 29/6)
    (hf : 2*d^2 + (β*m^2-d)^2 - m*v ≤ 0) :
    4*β^2*m^3 ≤ 29 := by
  apply le_of_mul_le_mul_right _ hm
  linarith only [hf,sq_nonneg (β*m^2-3*d),mul_le_mul_of_nonneg_left hv hm.le]

theorem box8_range {β m : ℝ} (hb : 1/10^9 < β)
    (hc : 4*β^2*m^3 ≤ 29) : m < 2000000 := by
  by_contra! h
  have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/10^9) hb.le 2
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2000000) h 3
  linarith only [hc,mul_le_mul h1 h2 (by norm_num) (sq_nonneg β)]

theorem PriceSolution.box8_failure (hs : PriceSolution α h u c)
    (hb : 1/10^9 < α-1) (hx : 0 ≤ x)
    (hf : regMargin (gaussianM u c) (α-1) x ≤ 0) :
    let M := gaussianM u c
    4*(α-1)^2*(M x)^3 ≤ 29 ∧ M x < 2000000 ∧ x < 4000000 ∧
      (M x < 5 ∨ M x-x < 5/4) ∧ M 0 < 130 := by
  have hm := gaussianM_pos hs.law c x
  have hc := box8_cubic hm (gaussianM_second_reg8 hs.law c x) hf
  have hr := box8_range hb hc
  have htx : x < 4000000 := by linarith only [hr,hs.half_gap x]
  have ht : gaussianM u c x < 5 ∨ gaussianM u c x-x < 5/4 := by
    by_contra! h
    obtain ⟨_,_,_,hv⟩ := hs.price
    have he := gap8_five hs.law (fun l hl => (hv l hl).1) hs.top hx h.1 h.2
    unfold regMargin at hf
    linarith only [he,hf,sq_nonneg ((α-1)*(gaussianM u c x)^2-deriv (gaussianM u c) x)]
  refine ⟨hc,hr,htx,ht,?_⟩
  by_contra! h
  have hl := (gaussianM_increasing hs.law c).monotone hx
  have hh := hs.unif8_barrier h hx (by linarith only [htx,h])
  rcases ht with h1|h1
  · linarith only [h1,hl,h]
  exact (not_lt_of_ge hh) h1

end Selection
