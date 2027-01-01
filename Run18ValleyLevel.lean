import Run18ValleyValues
import Run18ValleyExact

/-! A bounded depth integral formula for the lowest possible
inversion height among all cuts at a fixed dimension. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection


def Valley18Clear (n : ℕ) (c : ℝ) : Prop :=
  ∀ j ∈ Finset.range (n-1), valley18Area (orbit12Diagram (n+1) (j+2))
    (orbit11UniformWidth (j+2)) c = 0

def valley18Level (n : ℕ) : ℝ :=
  1 + orbit12Length {t ∈ Ioc (1:ℝ) 2 | Valley18Clear n t}

variable {n j : ℕ} {c : ℝ}

theorem valley18_curve (hj : j+2 ≤ n) :
    valley18Area (orbit12Diagram (n+1) (j+2)) (orbit11UniformWidth (j+2)) c = 0 ↔
    ∀ u v, 0 ≤ u → u < v → v ≤ orbit11UniformWidth (j+2) →
      orbit12Cut (n+1) (j+2) v < c →
        orbit12Cut (n+1) (j+2) u < orbit12Cut (n+1) (j+2) v := by
  have hd := hj.trans (Nat.le_succ n)
  have he := orbit12_diagram hd
  have hf := (orbit12_cut_continuous (by omega : 0 < j+2) hd).congr he
  rw [valley18_zero hf]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro v
  apply forall_congr'
  intro hu
  apply forall_congr'
  intro huv
  apply forall_congr'
  intro hv
  rw [he (show u ∈ Icc 0 (orbit11UniformWidth (j+2)) from ⟨hu,huv.le.trans hv⟩),
    he (show v ∈ Icc 0 (orbit11UniformWidth (j+2)) from ⟨hu.trans huv.le,hv⟩)]

theorem valley18_clear (hc : c ≤ 2) :
    Valley18Clear n c ↔ c ≤ sInf (valley18Values n) := by
  rw [valley18_iff hc]
  constructor
  · intro h k hk hd
    obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
    exact (valley18_curve hd).mp (h j (Finset.mem_range.mpr (by omega)))
  intro h j hj
  have hd : j+2 ≤ n := by have := Finset.mem_range.mp hj;omega
  exact (valley18_curve hd).mpr (h _ (by omega) hd)

theorem valley18_level (n : ℕ) : valley18Level n = sInf (valley18Values n) := by
  obtain ⟨hl,hu⟩ := valley18_bounds n
  have he : {t ∈ Ioc (1:ℝ) 2 | Valley18Clear n t} = Ioc 1 (sInf (valley18Values n)) := by
    ext t
    constructor
    · rintro ⟨ht,h⟩
      exact ⟨ht.1,(valley18_clear ht.2).mp h⟩
    intro ht
    exact ⟨⟨ht.1,ht.2.trans hu⟩,(valley18_clear (ht.2.trans hu)).mpr ht.2⟩
  rw [valley18Level,he,orbit12_length measurableSet_Ioc,Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hl)]
  ring

end Selection
