import Fx17Weights
import Fold17Join

noncomputable section
namespace Selection

variable {d : Word17Data} {v : ℕ → List Bound17Triple}
    {u a : ℕ → List ℕ}

def fx17Filled (a : ℕ → List ℕ) := half17Fill (fold17G (fx17Read a))

theorem fx17_rounding (hr : Bound17Rows v) (hm : Word17Rows d v)
    (hb : Word17Binding d (fx17Read u) (fx17Filled a)) (hw : Fx17Weights u)
    (ht : Fx17Tables a) : D17Rounding :=
  fold17_rounding hr hm hb (fx17_weights hw) (fx17_table ht)

theorem fx17_interval (hr : Bound17Rows v) (hm : Word17Rows d v)
    (hb : Word17Binding d (fx17Read u) (fx17Filled a)) (hw : Fx17Weights u)
    (ha : Fx17Tables a) {x y t : ℝ}
    (hx : x ∈ Set.Ioc (0:ℝ) (23/12)) (hy : y ∈ Set.Ioc (0:ℝ) 4)
    (hs : x+y < 4) (ht : t ∈ Set.Icc (1/8:ℝ) (1/4)) :
    0 < d16Kernel x y t :=
  d17_interval (fx17_rounding hr hm hb hw ha) hx hy hs ht

end Selection
