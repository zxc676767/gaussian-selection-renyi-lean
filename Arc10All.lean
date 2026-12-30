import Arc10Grid
import Arc10Signs
import Low10All

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def Arc10Moments (p h X V Y A B u v : ℝ) : Prop :=
  0 < arc10I X univ (arc10Score h) ∧ 0 < arc10I 0 (Ioi V) (arc10Score h) ∧
    Arc10Corners 0 Y u V (arc10Test p h A u) ∧ Arc10Corners Y X v V (arc10Test p h B v)

theorem arc10_pack {p h X V Y A B u v : ℝ} (ht : Arc10Moments p h X V Y A B u v)
    (ha : Arc10Point p h A u) (hb : Arc10Point p h B v) :
    Arc10Tests p h X V Y A B u v :=
  ⟨ht.1,ht.2.1,⟨ha.1,ha.2.1,ha.2.2,ht.2.2.1⟩,⟨hb.1,hb.2.1,hb.2.2,ht.2.2.2⟩⟩

def Arc10Integrals : Prop :=
  0 < arc10I 0 univ (arc10Score 0.9) ∧
  Arc10Moments 0.9 1.34 1.625 0.34 0.725 2.09 2.39 (-0.841) (-1.152) ∧
  Arc10Moments 1.34 1.78 2.875 1.17 2.075 3.36 3.8 0.102 (-0.249) ∧
  Arc10Moments 1.78 2.18 3.85 1.73 3.15 4.68 5.14 0.73 0.388 ∧
  Arc10Moments 2.18 2.54 4.675 2.18 3.975 5.9 6.32 1.213 0.879 ∧
  Arc10Moments 2.54 2.86 5.375 2.54 4.7 7.01 7.39 1.607 1.269 ∧
  Arc10Moments 2.86 3.15 6 2.86 5.325 8.01 8.35 1.945 1.598 ∧
  Arc10Moments 3.15 3.42 6.575 3.16 5.9 8.93 9.23 2.238 1.894 ∧
  Arc10Moments 3.42 3.66 7.075 3.41 6.425 9.75 10.03 2.544 2.164 ∧
  Arc10Moments 3.66 3.88 7.525 3.65 6.95 10.5 10.76 2.774 2.396 ∧
  Arc10Moments 3.88 4.09 7.95 3.87 7.35 11.18 11.42 3.033 2.633 ∧
  Arc10Moments 4.09 4.29 8.375 4.08 7.75 11.83 12.05 3.264 2.858 ∧
  Arc10Moments 4.29 4.47 8.725 4.27 8.1 12.42 12.64 3.54 3.06 ∧
  Arc10Moments 4.47 4.64 9.075 4.44 8.5 12.98 13.18 3.679 3.248 ∧
  Arc10Moments 4.64 4.79 9.4 4.6 8.825 13.48 13.68 3.874 3.411 ∧
  Arc10Moments 4.79 4.93 9.675 4.75 9.125 13.94 14.12 3.995 3.575 ∧
  Arc10Moments 4.93 5 9.825 4.82 9.225 14.27 14.43 4.132 3.714

theorem arc10_check (h : Arc10Integrals) : Arc10Grid := by
  obtain ⟨hl,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  exact ⟨hl,
    arc10_pack h0 arc10_p00 arc10_p01,
    arc10_pack h1 arc10_p02 arc10_p03,
    arc10_pack h2 arc10_p04 arc10_p05,
    arc10_pack h3 arc10_p06 arc10_p07,
    arc10_pack h4 arc10_p08 arc10_p09,
    arc10_pack h5 arc10_p10 arc10_p11,
    arc10_pack h6 arc10_p12 arc10_p13,
    arc10_pack h7 arc10_p14 arc10_p15,
    arc10_pack h8 arc10_p16 arc10_p17,
    arc10_pack h9 arc10_p18 arc10_p19,
    arc10_pack h10 arc10_p20 arc10_p21,
    arc10_pack h11 arc10_p22 arc10_p23,
    arc10_pack h12 arc10_p24 arc10_p25,
    arc10_pack h13 arc10_p26 arc10_p27,
    arc10_pack h14 arc10_p28 arc10_p29,
    arc10_pack h15 arc10_p30 arc10_p31⟩

theorem arc10_low (h : Arc10Integrals) : Slide10Test := arc10_table (arc10_check h)

theorem arc10_three {n : ℕ} [NeZero n] {α h : ℝ} {p : Fin n → ℝ}
    (ha : 1 < α) (hp : Law p) (he : entropy α p = h) (ht : Arc10Integrals)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ∨
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 3 :=
  gaussian_low10_three ha hp he (arc10_low ht) hm

end Selection
