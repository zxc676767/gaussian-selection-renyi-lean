import Run18SpreadHead
import Run18ExchangeRateResult

/-! Relative comparison of log odds under the two necessary inequalities. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q v : Fin n → ℝ} {i j k w : Fin n}
  {a h b E x z r u s t c d : ℝ}

theorem PriceSolution.spread18_ratio (hv : PriceSolution a h p v)
    (ha : 1 < a) (hn : 3 ≤ n) (hh : h < log 2)
    (hK : 10 ≤ bandtest18K h) (hE : regime18E n (bandtest18K h) ≤ 1/10)
    (hm : 0 < m) (hl : m < l) (hl' : l ≤ n)
    (H : BandTest18Pair p a h i j) (ht : TwoPattern p 1 m)
    (hq : Law q) (Q : BandTest18Pair q a h k w) (hu : TwoPattern q 1 l)
    (hr : 1-p i ≤ (1+2*log ((l:ℝ)/m)/(v i-v j)^2)*(1-q k)) :
    log (q k/q w) ≤ (1+2*regime18E n (bandtest18K h))*log (p i/p j) := by
  have hb := log_pos ((one_lt_div H.pos).mpr H.lt)
  have hz := regime18_ratio hm hl' (hm.trans hl) hK H.bracket.1
  have hx := sub_pos.mpr (hv.ordered ha H.pos H.lt)
  have hd := law_le_one hq k
  have hr' := spread18_mass hb hE hz hx (hv.regime18_gap ha hn H hK) (sub_nonneg.mpr hd) hr
  have hc := H.spread18_head hv.law ha hv.level hh (Q.pos.trans Q.lt) hd
  have he := spread18_odds (H.pos.trans H.lt) (Q.pos.trans Q.lt) H.pos Q.pos hc hm (hm.trans hl)
    ((H.exchangerate18_values ht).exchangerate18_total hv.law)
    ((Q.exchangerate18_values hu).exchangerate18_total hq) hr'
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith only [he,hz,hn',regime18_level hK H.bracket.1 n]

end Selection
