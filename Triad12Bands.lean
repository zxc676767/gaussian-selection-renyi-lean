import Triad12Caps
import Triad12Strip1
import Triad12Strip2
import Triad12Strip3
import Triad12Strip4
import Triad12Strip5

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

set_option maxHeartbeats 1800000
variable {x p q b β : ℝ}

theorem triad12_bands (hp : 0 < p) (h2 : p < 2) (hq : 0 < q) (h6 : q ≤ 6)
    (hb : 0 < β) (hr : β ≤ 0.135) (hx : 0 < x)
    (hc : p*(exp q-exp (β*q)) ≤ 2*q+1.1*q^2)
    (hP : p ≤ 1.275*x) (hb' : 0 < b)
    (hn : b*exp p+b+b*exp (-q) = 1) (hh : b*exp p-b ≤ 0.566*x) :
    ∃ C, 0 < C ∧ p ≤ C*x ∧ 0 ≤ triad12Con C p q := by
  rcases le_total q 2.3 with hq1|hl2
  · exact ⟨1.275,by norm_num,hP,triad12_strip_1 hp h2.le hq hq1⟩
  rcases le_total q 2.85 with hq2|hl3
  · have hu := triad12_chord_cap hq h6 hb hr hc hl2 triad12_el_2
      (by norm_num : (0:ℝ)<1.25) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨1.275,by norm_num,hP,triad12_strip_2 hp hu hq hq2⟩
  rcases le_total q 3.5 with hq3|hl4
  · have hu := triad12_chord_cap hq h6 hb hr hc hl3 triad12_el_3
      (by norm_num : (0:ℝ)<0.95) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨1.251,by norm_num,triad12_pair_cap hp hx hb' hn hh
      (triad12_el_3.trans (exp_le_exp.mpr hl3)) (by norm_num) hu (by norm_num),
      triad12_strip_3 hp hu hq hq3⟩
  rcases le_total q 4.8 with hq4|hl5
  · have hu := triad12_chord_cap hq h6 hb hr hc hl4 triad12_el_4
      (by norm_num : (0:ℝ)<0.66) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨1.191,by norm_num,triad12_pair_cap hp hx hb' hn hh
      (triad12_el_4.trans (exp_le_exp.mpr hl4)) (by norm_num) hu (by norm_num),
      triad12_strip_4 hp hu hq hq4⟩
  have hu := triad12_chord_cap hq h6 hb hr hc hl5 triad12_el_5
    (by norm_num : (0:ℝ)<0.3) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨1.146,by norm_num,triad12_pair_cap hp hx hb' hn hh
    (triad12_el_5.trans (exp_le_exp.mpr hl5)) (by norm_num) hu (by norm_num),
    triad12_strip_5 hp hu hq h6⟩

end Selection
