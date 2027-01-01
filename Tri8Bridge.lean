import Tri8Ray
import Tri8Unit
import Tri8Orbit

/-! A compact test using only integrals of exponentials on [0, 1],
equivalent to the three-label assertion. The two orbit theorems at
the end require this test only at the critical order. -/
noncomputable section
open Real Set
namespace Selection

def tri8UnitProb (a b : ℝ) := 1/3 +
  ∫ u in (0:ℝ)..1, a*tri8UnitWeight (a*u) (b*u)+b*tri8UnitWeight (b*u) (a*u)

def tri8UnitSplit (e : ℝ) := 2*tri8UnitWeight 0 e + tri8UnitWeight e 0

theorem tri8_mass_unit (a b : ℝ) : tri8Mass a b = tri8UnitProb a b := by
  simp only [tri8_mass_eval,tri8Prob,tri8UnitProb,tri8_weight_unit]

theorem tri8_split_unit (e : ℝ) : tri8Split e = tri8UnitSplit e := by
  simp only [tri8_split_eval,tri8UnitSplit,tri8_weight_unit]

def tri8UnitBody (α d e : ℝ) : ℝ :=
  e*(tri8UnitProb d (d+e))^(α-1) - (d+e)*(tri8UnitProb (-d) e)^(α-1) +
    d*(tri8UnitProb (-e) (-(d+e)))^(α-1)

def tri8UnitAtTop (α e : ℝ) : ℝ :=
  e*(tri8UnitSplit e*(α-1)*(tri8UnitProb 0 e)^(α-1-1)) -
    (tri8UnitProb 0 e)^(α-1) + (tri8UnitProb (-e) (-e))^(α-1)

def tri8UnitAtBottom (α d : ℝ) : ℝ :=
  (tri8UnitProb d d)^(α-1) - (tri8UnitProb 0 (-d))^(α-1) -
    d*(tri8UnitSplit (-d)*(α-1)*(tri8UnitProb 0 (-d))^(α-1-1))

def Tri8UnitBox (α : ℝ) : Prop :=
  (∀ d e : ℝ, 0 < d → 0 < e → d < 2.8 → e < 2.91 → d+e < 16/5 →
    α-triadOrder < 2*(d+e) → 0 < tri8UnitBody α d e) ∧
  (∀ e : ℝ, 0 < e → e < 2.91 → α-triadOrder < 2*e → 0 < tri8UnitAtTop α e) ∧
  (∀ d : ℝ, 0 < d → d < 2.8 → α-triadOrder < 2*d → 0 < tri8UnitAtBottom α d)

variable {n : ℕ} [NeZero n] {α h : ℝ}

theorem tri8_unit_box : Tri8UnitBox α ↔ Tri8Box α := by
  simp only [Tri8Box,Tri8UnitBox,tri8Body,tri8AtTop,tri8AtBottom,
    tri8UnitBody,tri8UnitAtTop,tri8UnitAtBottom,tri8_mass_unit,tri8_split_unit]

theorem tri8_unit_iff (ha : 1.23 ≤ α) : RankThree α ↔ Tri8UnitBox α :=
  (tri8_box_iff ha).trans tri8_unit_box.symm

theorem tri8_unit_min_P (ha0 : triadOrder ≤ α) (hc : Tri8UnitBox triadOrder)
    (hg : n ≤ 3 ∨ RankGrid) (hh : h ∈ Icc 0 (log n)) :
    ∃ P : Fin n → ℝ, Law P ∧ entropy α P = h ∧ Antitone P ∧
      (positiveSupport P).card = ⌈exp h⌉₊ ∧
      (TwoPattern P ⌈exp h⌉₊ 0 ∨ TwoPattern P (⌈exp h⌉₊-1) 1) ∧
      IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} P ∧
      ∀ q : Fin n → ℝ,
        (Law q ∧ entropy α q = h ∧ IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q) ↔
          ∃ σ : Equiv.Perm (Fin n), q = P ∘ σ :=
  tri8_phase_min_P ha0 (tri8_unit_box.mp hc) hg hh

theorem tri8_unit_max_Q (ha0 : triadOrder ≤ α) (hc : Tri8UnitBox triadOrder) (hg : n ≤ 3 ∨ RankGrid)
    (hh : 0 < h) (hu : h < log n) :
    ∃ Q ∈ fullList n α h, TwoPattern Q 1 (n-1) ∧
      ∀ p : Fin n → ℝ,
        (Law p ∧ entropy α p = h ∧ IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} p) ↔
          ∃ σ : Equiv.Perm (Fin n), p = Q ∘ σ :=
  tri8_phase_max_Q ha0 (tri8_unit_box.mp hc) hg hh hu

end Selection
