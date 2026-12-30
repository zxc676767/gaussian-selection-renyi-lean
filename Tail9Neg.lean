import Tail9Bound

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def tail9A (v : ℝ) := 24*v^3-14*v^2-5*v+1
set_option maxHeartbeats 1300000

theorem tail9_compare (t : ℝ) :
    wr9_h t = (millsV t)^5 * tail9H (millsV t) -
      (4*(1-millsV t)*(tail9U (millsV t)+(millsL t)^2)+tail9A (millsV t)) * tail9E t := by
  unfold wr9_h tail9E tail9U tail9A tail9H
  ring

theorem tail9_negative : ∀ᶠ t in atBot, wr9P t < 0 := by
  have hh : Continuous tail9H := by unfold tail9H;fun_prop
  have ha : Continuous tail9A := by unfold tail9A;fun_prop
  filter_upwards [tail9_bound,millsV_left_limit.eventually
    (hh.continuousAt.eventually (gt_mem_nhds (by norm_num [tail9H] : tail9H 0 < 0))),
    millsV_left_limit.eventually
    (ha.continuousAt.eventually (lt_mem_nhds (by norm_num [tail9A] : 0 < tail9A 0)))] with t ht hH hA
  have hp := sq_pos_of_pos (millsL_pos t)
  have hl := hp.trans (sub_pos.mp ht)
  have hc := add_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<4)
    (sub_pos.mpr (millsV_lt_one t))) (add_pos hl hp)) hA
  unfold wr9P
  apply div_neg_of_neg_of_pos _ (mul_pos (millsL_pos t) (millsB_pos t))
  rw [tail9_compare]
  exact sub_neg.mpr ((mul_neg_of_pos_of_neg (pow_pos (millsV_pos t) _) hH).trans (mul_pos hc ht))

end Selection
