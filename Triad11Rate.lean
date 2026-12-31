import Triad11Bridge

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open SharpGap

variable {n : ℕ} {u v : Fin n → ℝ} {α h : ℝ}

/-- Quantitative rigidity at the critical order. No optimality assumption
enters this bound on a calibrated three-coordinate stationary point. -/
theorem PriceSolution.triad11_rigidity (hs : PriceSolution α h u v)
    (hc : Sharp10Matched) (ha : 123/100 ≤ α) (hn : (positiveSupport u).card = 3)
    {i j k : Fin n} (hk : 0 < u k) (hkj : u k < u j) (hji : u j < u i) :
    (v i-v k)^2 < 8*10^8*(triadOrder-α) := by
  have ha' : 1 < α := by linarith only [ha]
  have hj := hk.trans hkj
  have hi := hj.trans hji
  have h1 := hs.ordered ha' hj hji
  have h2 := hs.ordered ha' hk hkj
  have hd := sub_pos.mpr (h2.trans h1)
  have hnot : ¬0 < divided (scorePower u v α) (v i) (v j) -
      divided (scorePower u v α) (v j) (v k) := by
    rw [divided,if_neg h1.ne,divided,if_neg h2.ne,hs.collinear ha' hk hkj hji,sub_self]
    exact lt_irrefl _
  have hw : v i-v k < 16/5 := by
    by_contra! h
    exact hnot (tri8_sides hs.law hn hi hj hk (fun e => hji.ne (congrArg u e.symm))
      (fun e => hkj.ne (congrArg u e.symm)) h1.le h2.le ha (Or.inl h))
  let ε := triad11Tau*(v i-v k)^2/8
  have hε : ε ∈ Ioc (0:ℝ) (1/10^5) := by
    unfold ε triad11Tau
    exact ⟨by positivity,by linarith only [pow_le_pow_left₀ hd.le hw.le 2]⟩
  by_contra! h
  have hb : triadOrder-ε/100 ≤ α := by
    unfold ε triad11Tau
    linarith only [h]
  exact hnot (triad11_long_secant hc hε hb hs.law hn hi hj hk h2 h1 (by unfold ε;linarith))

end Selection
