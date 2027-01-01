import Tri8Ray
import LongRatio

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open ProbabilityTheory
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

/-- Fourth order upper estimate of the Gaussian factor. -/
def triad12Bell (z : ℝ) := 1-z+z^2/2-z^3/6+z^4/24

def triad12Upper (x : ℝ) := 1/3+0.5643*((x/2+0.163*x^2/2)
      -(x^3/6+0.163*x^4/4)/4+(x^5/10+0.163*x^6/6)/32
      -(x^7/14+0.163*x^8/8)/384+(x^9/18+0.163*x^10/10)/6144)

def triad12E (x : ℝ) :=
  1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720

theorem triad12_bell {z : ℝ} (hz : 0 ≤ z) : exp (-z) ≤ triad12Bell z := by
  let f := fun t => triad12Bell t * exp t
  have hd (t) : HasDerivAt f (t^4/24*exp t) t := by
    have h := hasDerivAt_id' t
    convert ((((((h.const_sub 1).add ((h.pow 2).div_const 2)).sub ((h.pow 3).div_const 6)).add
      ((h.pow 4).div_const 24))).mul (hasDerivAt_exp t)) using 1
    ring
  have hm := monotone_of_deriv_nonneg (f := f) (fun t => (hd t).differentiableAt)
    (fun t => by rw [(hd t).deriv]; positivity)
  have h := hm hz
  change triad12Bell 0 * exp 0 ≤ triad12Bell z * exp z at h
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  simpa [triad12Bell] using h

theorem triad12_e_lower {t : ℝ} (ht : 0 ≤ t) : triad12E t ≤ exp t := by
  have h := sum_le_exp_of_nonneg ht 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact h

/-- A direct decomposition using nonnegative powers and one factor 1.57 − x. -/
theorem triad12_upper_sign {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1.57) :
    2*triad12Upper x ≤ (1-triad12Upper x)*triad12E (1.275*x) := by
  apply sub_nonneg.mp
  have hp := sub_nonneg.mpr hu
  rw [show (1-triad12Upper x)*triad12E (1.275*x)-2*triad12Upper x =
      (1.57-x)*(71/31400*x^1+
        9110621/308112500*x^2+
        1673396642143/61918288000000*x^3+
        1586205908580719/194423424320000000*x^4+
        6676233444263433763/9767832837836800000000*x^5+
        15322382501854315293497/30670995110807552000000000*x^6+
        6361558182919319599644642517/26965938901421999718400000000000*x^7+
        51752159299688103902869194301549/169346096300930158231552000000000000*x^8+
        2690091279183705922613417283089/11869346928234836983193600000000000*x^9+
        4430054941846525806494558730498320699/33393695421773019761996201984000000000000*x^10+
        41586256627728595712880452853001999499/524281018121836410263340371148800000000000*x^11+
        167197012509272065471394275754827824731783/3292484793805132656453777530814464000000000000*x^12+
        3369489957583460766821116363674584226034267/103384022525481165412648614467574169600000000000*x^13+
        26848843195025181925940528438068489332480440633/1298503322920043437582866597712731570176000000000000*x^14+
        1337736356504513393649288831230956168967637632389/101932510849223409850255027920449428258816000000000000*x^15)+
        5347303360339899235933760847658837951337114361596383/407730043396893639401020111681797713035264000000000000000*x^16 by unfold triad12E triad12Upper; ring]
  positivity

theorem triad12_upper_deriv (t : ℝ) : HasDerivAt triad12Upper
    (0.5643*(0.5+0.163*t)*triad12Bell (t^2/4)) t := by
  have h := hasDerivAt_id' t
  have g (m : ℕ) := ((h.pow m).const_mul 0.163).div_const (m:ℝ)
  have h1 := (h.div_const 2).add (g 2)
  have h2 := h1.sub ((((h.pow 3).div_const 6).add (g 4)).div_const 4)
  have h3 := h2.add ((((h.pow 5).div_const 10).add (g 6)).div_const 32)
  have h4 := h3.sub ((((h.pow 7).div_const 14).add (g 8)).div_const 384)
  have h5 := h4.add ((((h.pow 9).div_const 18).add (g 10)).div_const 6144)
  convert (h5.const_mul 0.5643).const_add (1/3) using 1
  unfold triad12Bell
  norm_num
  ring

end Selection
