import Run18BandTestRatio
import Run18BandTestChoose

/-! Both tests depend only on the entropy, order and dimension. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u T η : ℝ}

def BandTest18Large (n : ℕ) (a h : ℝ) : Prop :=
  2+2*(2+√(2*log (↑(n-1 : ℕ):ℝ)))/√(bandtest18K h) <
    min12J ((a-1)*bandtest18K h)

def BandTest18Small (n : ℕ) (a h : ℝ) : Prop :=
  min12J ((a-1)*bandtest18U n a h) <
    2-2*lowband18Loss (↑(n-1 : ℕ):ℝ) (bandtest18U n a h)/bandtest18K h

theorem PriceSolution.bandtest18_tests (hs : PriceSolution a h p v)
    (hn : 3 ≤ n) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2))
    (hf : AffinePricing (gaussianJ p v) p v (a-1) T η)
    (H : BandTest18Pair p a h i j) :
    (BandTest18Large n a h → nearRatio p v a T (p j) < 1) ∧
    (BandTest18Small n a h → 1 < nearRatio p v a T (p j)) := by
  have hk := bandtest18_pos hh
  have hb := sub_pos.mpr ha
  obtain ⟨hl,hu⟩ := hs.lowband18_interval ha hn H.pos H.lt H.rest hk H.bracket
  have he := hs.bandtest18_ratio ha hf H.pos H.lt
  rw [he] at hl hu
  have h1 := mul_pos hb hk
  have h2 := mul_pos hb (hk.trans_le H.bracket.1)
  have h3 := mul_pos hb ((hk.trans_le H.bracket.1).trans_le H.bracket.2)
  have hp := bandtest18_positive h2
  constructor
  · intro hg
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [mul_one]
    exact (hu.trans_lt hg).trans_le (bandtest18_growth.monotoneOn h1 h2
      (mul_le_mul_of_nonneg_left H.bracket.1 hb.le))
  intro hg
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [mul_one]
  exact ((bandtest18_growth.monotoneOn h2 h3
    (mul_le_mul_of_nonneg_left H.bracket.2 hb.le)).trans_lt hg).trans_le hl

end Selection
