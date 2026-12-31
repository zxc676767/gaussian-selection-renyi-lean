import Sharp10Join

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {x y z a b : ℝ}

def triad11Slack (x y : ℝ) :=
  (x^2+y^2)*((sharp10Aq y+1/10^15)*(sharp10Bq y+1/10^15))*(1/10^4)

def triad11Extra (a b c d : Cert8Box) :=
  cert8BoxMul (cert8BoxMul (cert8BoxPow a 2+cert8BoxPow b 2)
    (cert8BoxMul (c+cert8BoxRat 1 (10^15)) (d+cert8BoxRat 1 (10^15)))) (cert8BoxRat 1 (10^4))

def triad11Threshold (a b : Cert8Box) :=
  sharp10Threshold a b + triad11Extra a b (sharp10Ai b) (sharp10Bi b)

def Triad11Check (a b : Cert8Box) : Prop :=
  (cert8BoxConst (-3)).2 ≤ a.1 ∧ a.2 ≤ b.1 ∧ b.2 ≤ (cert8BoxConst 3).1 ∧
    (triad11Threshold a b).2 ≤ (sharp10Fi a).1 ∧ (triad11Threshold a b).2 ≤ (sharp10Fi b).1

def triad11Run (k a b : Cert8Box) (r s : Sharp10Data) : Bool :=
  let T := sharp10OutT a b s + triad11Extra a b s.1 s.2.1
  decide ((cert8BoxConst (-3)).2 ≤ a.1 ∧ a.2 ≤ b.1 ∧ b.2 ≤ (cert8BoxConst 3).1 ∧
    T.2 ≤ (sharp10OutF k a r).1 ∧ T.2 ≤ (sharp10OutF k b s).1)

theorem triad11_reuse {k a b : Cert8Box} {r s : Sharp10Data}
    (hk : sharp10Ki = k) (ha : sharp10Panels a 55 = r) (hb : sharp10Panels b 55 = s)
    (hc : triad11Run k a b r s = true) : Triad11Check a b := by
  obtain ⟨ha1,ha2,ha3⟩ := sharp10_panel_values ha
  obtain ⟨hb1,hb2,hb3⟩ := sharp10_panel_values hb
  simp only [Triad11Check,triad11Threshold,sharp10Threshold,sharp10Mi,sharp10Fi,
    hk,ha1,ha2,ha3,hb1,hb2,hb3]
  unfold triad11Run at hc
  exact of_decide_eq_true hc

theorem triad11_threshold {p q : Cert8Box} (hp : Cert8In p x) (hq : Cert8In q y) :
    Cert8In (triad11Threshold p q) (sharp10Mq y*(y-x)^2/8 + 1/10^15 + triad11Slack x y) := by
  obtain ⟨hA,hB,_⟩ := sharp10_integer hq
  have h1 := ((hp.pow 2).add (hq.pow 2)).mul
    ((hA.add (sharp10_eps 15)).mul (hB.add (sharp10_eps 15)))
  exact (sharp10_threshold hp hq).add (h1.mul (sharp10_eps 4))

def Triad11Edge (a b : ℝ) : Prop :=
  -3 ≤ a ∧ a ≤ b ∧ b ≤ 3 ∧
    sharp10Mq b*(b-a)^2/8 + 1/10^15 + triad11Slack a b ≤ sharp10Fq a ∧
    sharp10Mq b*(b-a)^2/8 + 1/10^15 + triad11Slack a b ≤ sharp10Fq b

theorem triad11_check {p q : Cert8Box} (hp : Cert8In p x) (hq : Cert8In q y)
    (h : Triad11Check p q) : Triad11Edge x y := by
  obtain ⟨hl,hm,hr,h1,h2⟩ := h
  have hn : Cert8In (cert8BoxConst (-3)) (-3) := by
    simpa only [Int.cast_neg,Int.cast_ofNat] using cert8_box_const (-3)
  have ht := triad11_threshold hp hq
  exact ⟨sharp10_order hn hp hl,sharp10_order hp hq hm,sharp10_order hq sharp10_three hr,
    sharp10_order ht (sharp10_Fi hp) h1,sharp10_order ht (sharp10_Fi hq) h2⟩

end Selection
