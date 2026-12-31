import Triad11Lower
import Triad11Discriminant

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {u v : Fin n → ℝ} {i j k : Fin n}

theorem triad11_match_floor (hc : Sharp10Matched) {m d y : ℝ} (h0 : 0.9 < m)
    (hm : gaussianM (nearUniform 3) 0 y = m)
    (hd : d ≤ deriv (gaussianM (nearUniform 3) 0) y) :
    d < (5/14)*m^2 := by
  have hp := nearUniform_law (by decide : 0 < 3)
  have hy : -1.28 < y :=
    (gaussianM_increasing hp 0).lt_iff_lt.mp ((triad11_anchor hc).trans (h0.trans_eq hm.symm))
  have hk : 0 < sharp9Kappa := by linarith only [sharp10_k.1]
  have hu : sharp9Kappa < 19/100 := by linarith only [sharp10_k.2]
  have hr : -0.114 < sharp9Ratio sharp9Kappa (-1.28) := by
    rw [sharp9Ratio,lt_div_iff₀ (sharp9_weight hk hu ⟨by norm_num,by norm_num⟩)]
    linarith only [sharp10_k.2]
  have hh := triad11_margin hc ⟨by norm_num,by norm_num⟩ hy
  have hm' : 0 < m := by linarith only [h0]
  have h1 := div_le_div_of_nonneg_right hd hm'.le
  have h2 := mul_lt_mul_of_pos_right triad_interval.2 hm'
  unfold sharp9H triad11Tau at hh
  rw [hm] at hh
  have h3 : d/m < 5/14*m := by linarith only [h0,h1,h2,hh,hr]
  linarith only [(div_lt_iff₀ hm').mp h3]

theorem triad11_lambda (hc : Sharp10Matched) (hp : Law u) (hn : (positiveSupport u).card = 3)
    (hi : 0 < u i) (hj : 0 < u j) (hk : 0 < u k) (h0 : v i = 0)
    (h1 : v j < v i) (h2 : v k < v j) {s : ℝ} (hs : 0 ≤ s) :
    1-triad11Q (gaussianJ u v) s ∈ Ioo (0:ℝ) (5/14) := by
  have h3 := h2.trans h1
  have hij : i ≠ j := fun e => h1.ne (congrArg v e.symm)
  have hik : i ≠ k := fun e => h3.ne (congrArg v e.symm)
  have hjk : j ≠ k := fun e => h2.ne (congrArg v e.symm)
  let m := (v i+v j+v k)/3
  have hz : v i+v j+v k = 3*m := by unfold m;ring
  have hs' : (∑ r ∈ positiveSupport u, v r) = ((3:ℕ):ℝ)*m := by
    rw [tri8_support hn hi hj hk hij hik hjk]
    simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,hij,hik,hjk,
      or_self,not_false_eq_true,Finset.sum_singleton]
    push_cast
    linarith only [hz]
  have hu (r) (hr : 0 < u r) : v r ≤ v i :=
    (tri8_range hn hi hj hk hij hjk h1.le h2.le h3 r hr).2
  obtain ⟨y,_,he,hd⟩ := sharp9_match hp (by decide : 0 < 3) hn.symm hs' hu
    ⟨i,hi,by linarith only [hz,h3,h1]⟩ ⟨k,hk,h3⟩ s
  have hM := triad11_global_M hp ⟨i,hi,h0⟩ hs
  have hl := gaussianM_deriv_pos hp v s
  have hb := triad11_match_floor hc hM he hd
  rw [(triad11_normM hp v s).1] at hl hb
  exact ⟨pos_of_mul_pos_left hl (sq_nonneg _),
    lt_of_mul_lt_mul_right hb (sq_nonneg _)⟩

end Selection
