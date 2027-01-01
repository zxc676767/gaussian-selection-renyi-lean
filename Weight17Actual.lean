import Fx17CheckW000
import Fx17CheckW001
import Fx17CheckW002
import Fx17CheckW003
import Fx17CheckW004
import Fx17CheckW005
import Fx17CheckW006
import Fx17Final

/-! All 1,792 actual weight codes. All computed integers are checked
by the kernel. This file does not assume a table of weight bounds. -/
noncomputable section
namespace Selection

def weight17Rows : ℕ → List ℕ
  | 0 => fx17samplew0000
  | 1 => fx17samplew0001
  | 2 => fx17samplew0002
  | 3 => fx17samplew0003
  | 4 => fx17samplew0004
  | 5 => fx17samplew0005
  | 6 => fx17samplew0006
  | 7 => fx17samplew0007
  | 8 => fx17samplew0008
  | 9 => fx17samplew0009
  | 10 => fx17samplew0010
  | 11 => fx17samplew0011
  | 12 => fx17samplew0012
  | 13 => fx17samplew0013
  | 14 => fx17samplew0014
  | 15 => fx17samplew0015
  | 16 => fx17samplew0016
  | 17 => fx17samplew0017
  | 18 => fx17samplew0018
  | 19 => fx17samplew0019
  | 20 => fx17samplew0020
  | 21 => fx17samplew0021
  | 22 => fx17samplew0022
  | 23 => fx17samplew0023
  | 24 => fx17samplew0024
  | 25 => fx17samplew0025
  | 26 => fx17samplew0026
  | 27 => fx17samplew0027
  | _ => []

theorem weight17_checked : Fx17Weights weight17Rows := by
  intro k hk
  interval_cases k
  · exact fx17_pass_w0000
  · exact fx17_pass_w0001
  · exact fx17_pass_w0002
  · exact fx17_pass_w0003
  · exact fx17_pass_w0004
  · exact fx17_pass_w0005
  · exact fx17_pass_w0006
  · exact fx17_pass_w0007
  · exact fx17_pass_w0008
  · exact fx17_pass_w0009
  · exact fx17_pass_w0010
  · exact fx17_pass_w0011
  · exact fx17_pass_w0012
  · exact fx17_pass_w0013
  · exact fx17_pass_w0014
  · exact fx17_pass_w0015
  · exact fx17_pass_w0016
  · exact fx17_pass_w0017
  · exact fx17_pass_w0018
  · exact fx17_pass_w0019
  · exact fx17_pass_w0020
  · exact fx17_pass_w0021
  · exact fx17_pass_w0022
  · exact fx17_pass_w0023
  · exact fx17_pass_w0024
  · exact fx17_pass_w0025
  · exact fx17_pass_w0026
  · exact fx17_pass_w0027

def weight17Code : Dot17Vector := fx17Read weight17Rows

theorem weight17_rational : Rat17Weights weight17Code := fx17_weights weight17_checked

theorem weight17_actual : Dot17Weights weight17Code := rat17_weights weight17_rational

/-- Uniform, unconditional real estimate for the chosen integer weights. -/
theorem weight17_error {k i : ℕ} (hk : k < 28) (hi : i < 64) :
    |dot17K k i - (weight17Code k i:ℝ)/10^36| ≤ 1/10^36 :=
  (weight17_actual k hk i hi).2

variable {d : Word17Data} {v : ℕ → List Bound17Triple} {a : ℕ → List ℕ}

theorem weight17_rounding (hr : Bound17Rows v) (hm : Word17Rows d v)
    (hb : Word17Binding d weight17Code (fx17Filled a)) (ha : Fx17Tables a) :
    D17Rounding := fx17_rounding hr hm hb weight17_checked ha

theorem weight17_interval (hr : Bound17Rows v) (hm : Word17Rows d v)
    (hb : Word17Binding d weight17Code (fx17Filled a)) (ha : Fx17Tables a)
    {x y t : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) (23/12)) (hy : y ∈ Set.Ioc (0:ℝ) 4)
    (hs : x+y < 4) (ht : t ∈ Set.Icc (1/8:ℝ) (1/4)) :
    0 < d16Kernel x y t :=
  d17_interval (weight17_rounding hr hm hb ha) hx hy hs ht

theorem PriceSolution.weight17_exclude {n : ℕ} {p z : Fin n → ℝ} {i j k : Fin n}
    {α h T η : ℝ} (hs : PriceSolution α h p z)
    (hr : Bound17Rows v) (hm : Word17Rows d v)
    (hb : Word17Binding d weight17Code (fx17Filled a)) (ha' : Fx17Tables a)
    (ha : 1 < α) (hj : 0 < p j) (hjk : p j < p k) (hki : p k < p i)
    (hn : (positiveSupport p).card = 3)
    (hT : 0 < T) (hc : ∀ l ∈ positiveSupport p, z l = η + T * (p l)^(α-1)) :
    ¬ diagonalTest α T p z (blockStep p i j 1 ((z k-z j)/(z i-z k))) :=
  hs.d17_exclude (weight17_rounding hr hm hb ha') ha hj hjk hki hn hT hc

end Selection
