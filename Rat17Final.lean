import Rat17Columns

noncomputable section
namespace Selection

variable {d : Word17Data} {v : ℕ → List Bound17Triple}
    {w : Dot17Vector} {G : ℤ → Dot17Vector}

/-- The five hypotheses involve only natural numbers, integers, lists,
finite sums and rational arithmetic on a fixed bounded set of indices. -/
theorem rat17_interval (hr : Bound17Rows v) (hm : Word17Rows d v)
    (hb : Word17Binding d w (half17Fill G)) (hw : Rat17Weights w)
    (hg : Rat17Columns G) {x y t : ℝ}
    (hx : x ∈ Set.Ioc (0:ℝ) (23/12)) (hy : y ∈ Set.Ioc (0:ℝ) 4)
    (hs : x+y < 4) (ht : t ∈ Set.Icc (1/8:ℝ) (1/4)) :
    0 < d16Kernel x y t :=
  d17_interval (rat17_rounding hr hm hb hw hg) hx hy hs ht

variable {n : ℕ} {p z : Fin n → ℝ} {i j k : Fin n} {α h T η : ℝ}

theorem PriceSolution.rat17_exclude (hs : PriceSolution α h p z)
    (hr : Bound17Rows v) (hm : Word17Rows d v)
    (hb : Word17Binding d w (half17Fill G)) (hw : Rat17Weights w)
    (hg : Rat17Columns G)
    (ha : 1 < α) (hj : 0 < p j) (hjk : p j < p k) (hki : p k < p i)
    (hn : (positiveSupport p).card = 3)
    (hT : 0 < T) (hc : ∀ l ∈ positiveSupport p, z l = η + T * (p l)^(α-1)) :
    ¬ diagonalTest α T p z (blockStep p i j 1 ((z k-z j)/(z i-z k))) :=
  hs.d17_exclude (rat17_rounding hr hm hb hw hg) ha hj hjk hki hn hT hc

end Selection
