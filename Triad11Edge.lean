import Triad11Slack
import Triad11Samples

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {a b x : ℝ}

def Triad11Floor (x : ℝ) : Prop :=
  x^2 * (sharp9P x * sharp10B x) * (1/10^4) ≤ sharp10F x

theorem triad11_edge_floor (h : Triad11Edge a b) :
    ∀ t ∈ Icc a b, Triad11Floor t := by
  obtain ⟨ha,hab,hb,hl,hr⟩ := h
  have h2 : |b| ≤ 3 := abs_le.mpr ⟨ha.trans hab,hb⟩
  have hm := sharp10Mq_cap h2
  have hp : 0 ≤ sharp10Mq b := by
    have h1 := sharp10P_pos b
    have h2 := sharp10B_pos b
    have h3 := sharp10C_pos b
    apply le_trans _ hm
    unfold sharp10Cap
    positivity
  have hsl : ∀ t ∈ Icc a b, triad11Slack a b ≤ sharp10F t := by
    refine sharp10_chord_floor hab hp ?_ ?_ ?_
    · intro t ht
      exact (sharp10V_cap (abs_le.mpr ⟨ha.trans ht.1,ht.2.trans hb⟩) ht.2).trans hm
    · linarith only [hl,(abs_le.mp (sharp10Fq_fine (abs_le.mpr ⟨ha,hab.trans hb⟩))).2]
    linarith only [hr,(abs_le.mp (sharp10Fq_fine h2)).2]
  intro t ht
  have hs : t^2 ≤ a^2+b^2 := by
    rcases le_total t 0 with h|h
    · linarith only [mul_nonneg (sub_nonneg.mpr ht.1) (show 0 ≤ -a-t by
        linarith only [h,ht.1]),sq_nonneg b]
    linarith only [pow_le_pow_left₀ h ht.2 2,sq_nonneg a]
  have hq := sharp10_quad h2
  have hA : sharp9P t ≤ sharp10Aq b+1/10^15 :=
    (sharp10P_inc.monotone ht.2).trans (by linarith only [(abs_le.mp hq.1).1])
  have hB : sharp10B t ≤ sharp10Bq b+1/10^15 :=
    (sharp10B_inc.monotone ht.2).trans (by linarith only [(abs_le.mp hq.2.1).1])
  apply le_trans _ (hsl t ht)
  exact mul_le_mul_of_nonneg_right (mul_le_mul hs
    (mul_le_mul hA hB (sharp10B_pos t).le ((sharp10P_pos t).le.trans hA))
    (mul_pos (sharp10P_pos t) (sharp10B_pos t)).le (by positivity)) (by positivity)

theorem triad11_small_floor (hx : |x| ≤ 0.005) : Triad11Floor x := by
  have h : |x| ≤ 3 := by linarith only [hx]
  have hA := abs_le.mp (sharp10_bigA h).2.2
  have hB := abs_le.mp (sharp10_bigB h).2.2
  have ha : sharp9P x ≤ 0.4 := by linarith only [sharp9_P0,hA.2,hx]
  have hb : sharp10B x ≤ 0.45 := by linarith only [triad11_B_initial.2,hB.2,hx]
  apply le_trans _ (sharp10_radius hx)
  have hh := mul_le_mul ha hb (sharp10B_pos x).le (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg x),sq_nonneg x]

end Selection
