import Min12Positive

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {a b c x y D U V r s t β : ℝ}

def min12EP (a b c x y D U V t : ℝ) :=
  min12F (D*(y^2/a)) (D*(x^2/c)) (D*((x+y)^2/b)) U V (log (a/b)) (log (b/c)) t

/- The two endpoint signs alone control every order between them.
The proof uses the third weighted derivative and no grid in the order.
Only the logarithmic slope restriction is needed. -/
set_option maxHeartbeats 850000 in
theorem min12_pair (ha : b < a) (hb : c < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hD : 0 < D)
    (h : y*log (a/b) < x*log (b/c)) (hr : 0 < r) (hs : s ≤ 1)
    (hr' : min12EP a b c x y D U V r < 0) (hs' : min12EP a b c x y D U V s < 0)
    (ht : t ∈ Ioo r s) : min12EP a b c x y D U V t < 0 := by
  let A := D*(y^2/a)
  let B := D*(x^2/c)
  let C := D*((x+y)^2/b)
  let p := log (a/b)
  let q := log (b/c)
  let H := min12Chain A B C U V p q
  have hp : 0 < p := log_pos ((one_lt_div (hc.trans hb)).mpr ha)
  have hq : 0 < q := log_pos ((one_lt_div hc).mpr hb)
  have h₀ : H 0 = 0 := by simp [H,min12Chain,min12Scale]
  have hh (u : ℝ) (hu : 0 < u) : u * min12EP a b c x y D U V u = H u :=
    min12_F_scale hp hq hu A B C U V
  have ht' := hr.trans ht.1
  have hs'' := ht'.trans ht.2
  have h₁ : H r < 0 := (hh r hr).symm.trans_lt (mul_neg_of_pos_of_neg hr hr')
  have h₂ : H s < 0 := (hh s hs'').symm.trans_lt (mul_neg_of_pos_of_neg hs'' hs')
  have hm : H t < 0 := min12_weighted_three (min12_chain_first A B C U V p q)
    (min12_chain_second A B C U V p q) (fun u => ⟨_,min12_chain_third A B C V p q u,
      fun hu => (mul_pos (exp_pos _)
        (min12_third_pos ha hb hc hx hy hD h (hu.2.trans_le hs))).le⟩)
    hr ht.1 ht.2 h₀ h₁ h₂
  exact neg_of_mul_neg_right ((hh t ht').trans_lt hm) ht'.le

theorem min12_pair_station (ha : b < a) (hb : c < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hD : 0 < D) (hr : 0 < r) (hs : s ≤ 1)
    (hr' : min12EP a b c x y D U V r < 0) (hs' : min12EP a b c x y D U V s < 0)
    (ht : β ∈ Ioo r s) (hz : min12Score a b c x y β = 0) :
    min12EP a b c x y D U V β < 0 :=
  min12_pair ha hb hc hx hy hD
    (min12_log_order hx hy (log_pos ((one_lt_div (hc.trans hb)).mpr ha)) (hr.trans ht.1) hz)
    hr hs hr' hs' ht

end Selection
