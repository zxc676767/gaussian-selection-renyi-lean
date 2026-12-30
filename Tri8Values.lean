import Tri8Normal

/-! The only scalar expressions needed for a three-coordinate test.
The two edges have no derivative hypotheses and no zero denominators. -/
noncomputable section
open Real SharpGap
namespace Selection

def tri8Body (α d e : ℝ) : ℝ :=
  e*(tri8Mass d (d+e))^(α-1) - (d+e)*(tri8Mass (-d) e)^(α-1) +
    d*(tri8Mass (-e) (-(d+e)))^(α-1)

def tri8AtTop (α e : ℝ) : ℝ :=
  e*(tri8Split e*(α-1)*(tri8Mass 0 e)^(α-1-1)) -
    (tri8Mass 0 e)^(α-1) + (tri8Mass (-e) (-e))^(α-1)

def tri8AtBottom (α d : ℝ) : ℝ :=
  (tri8Mass d d)^(α-1) - (tri8Mass 0 (-d))^(α-1) -
    d*(tri8Split (-d)*(α-1)*(tri8Mass 0 (-d))^(α-1-1))

theorem tri8_body_quotient {f : ℝ → ℝ} {a b c d e : ℝ}
    (h1 : a-b = d) (h2 : b-c = e) (hd : 0 < d) (he : 0 < e) :
    0 < divided f a b - divided f b c ↔
      0 < e*f a - (d+e)*f b + d*f c := by
  rw [divided,if_neg (sub_pos.mp (hd.trans_eq h1.symm)).ne,
    divided,if_neg (sub_pos.mp (he.trans_eq h2.symm)).ne,h1,h2,
    sub_pos,div_lt_div_iff₀ he hd]
  constructor <;> intro h <;> linarith only [h]

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {d e : ℝ}

theorem tri8_body_equiv (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : v i-v j=d) (h2 : v j-v k=e) (hd : 0 < d) (he : 0 < e) (α : ℝ) :
    0 < divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v k) ↔
      0 < tri8Body α d e := by
  rw [tri8_body_quotient h1 h2 hd he]
  unfold scorePower tri8Body
  rw [tri8_mass hn hi hj hk hij hik hjk,tri8_mass hn hj hi hk hij.symm hjk hik,
    tri8_mass hn hk hj hi hjk.symm hik.symm hij.symm,h1,h2,
    show v i-v k = d+e by linarith only [h1,h2],
    show v j-v i = -d by linarith only [h1],show v k-v j = -e by linarith only [h2],
    show v k-v i = -(d+e) by linarith only [h1,h2]]

theorem tri8_top_equiv (hp : Law p) (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : v i=v j) (h2 : v j-v k=e) (he : 0 < e) (α : ℝ) :
    0 < divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v k) ↔
      0 < tri8AtTop α e := by
  rw [divided,if_pos h1.symm,divided,if_neg (sub_pos.mp (he.trans_eq h2.symm)).ne,
    tri8_split_power hp hn hj hi hk hij.symm hjk hik h1.symm,h2,
    sub_pos,div_lt_iff₀ he]
  unfold scorePower tri8AtTop
  rw [tri8_mass hn hj hi hk hij.symm hjk hik,tri8_mass hn hk hj hi hjk.symm hik.symm hij.symm,
    h1,sub_self,h2,show v k-v j = -e by linarith only [h2]]
  constructor <;> intro h <;> linarith only [h]

theorem tri8_bottom_equiv (hp : Law p) (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : v i-v j=d) (h2 : v j=v k) (hd : 0 < d) (α : ℝ) :
    0 < divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v k) ↔
      0 < tri8AtBottom α d := by
  rw [divided,if_neg (sub_pos.mp (hd.trans_eq h1.symm)).ne,divided,if_pos h2.symm,
    tri8_split_power hp hn hk hj hi hjk.symm hik.symm hij.symm h2.symm,
    sub_pos,h1,lt_div_iff₀ hd]
  unfold scorePower tri8AtBottom
  rw [tri8_mass hn hi hj hk hij hik hjk,tri8_mass hn hj hk hi hjk hij.symm hik.symm,
    ← h2,h1,sub_self,show v j-v i = -d by linarith only [h1]]
  constructor <;> intro h <;> linarith only [h]

end Selection
