import Run18SpreadTest
import Run18SpreadRatio

/-! Exclusion of every strictly smaller two-level support at once. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q v : Fin n → ℝ} {i j k w : Fin n}
  {a h b E x z r u s t c d : ℝ}

theorem spread18_exclude [NeZero n]
    (ha : 1 < a) (hn : 3 ≤ n) (hh : h < log 2)
    (hK : 10 ≤ bandtest18K h) (hE : regime18E n (bandtest18K h) ≤ 1/10)
    (hg : Spread18Test n a h)
    (hm : 0 < m) (hl : m < l) (hl' : l ≤ n)
    (hp : Law p) (he : entropy a p = h)
    (H : BandTest18Pair p a h i j) (ht : TwoPattern p 1 m)
    (hq : Law q) (hf : entropy a q = h)
    (Q : BandTest18Pair q a h k w) (hu : TwoPattern q 1 l)
    (ho : IsMinOn gaussianWidth {s | Law s ∧ entropy a s = h} p) : False := by
  obtain ⟨v,hv,_,hr,hx⟩ := exchangerate18_obstruction hp he ha H ht hm hl hq hf Q hu ho
  have hb := log_pos ((one_lt_div H.pos).mpr H.lt)
  have hz := log_pos ((one_lt_div Q.pos).mpr Q.lt)
  have hd := hv.spread18_ratio ha hn hh hK hE hm hl hl' H ht hq Q hu hr
  have hc := spread18_upper ha (regime18_small hn hK hE).1.le hb hz Q.bracket.2 hg hd
  have h0 := log_pos ((one_lt_div (show (0:ℝ) < m by exact_mod_cast hm)).mpr
    (show (m:ℝ) < l by exact_mod_cast hl))
  linarith only [hx,hc,h0,hv.regime18_gap ha hn H hK]

end Selection
