import Quad10Defs

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem quad10_step {X A : Cert8Box} {G : Cert8Box → Cert8Box}
    {n : ℕ} {p q : Cert8Box} (hp : quad10Total X A G n = p)
    (hq : quad10Group X A G n 64 = q) :
    quad10Total X A G (n+1) = p+q := by rw [quad10Total,hp,hq]

theorem quad10_sum_zero (X A : Cert8Box) (G : Cert8Box → Cert8Box) :
    quad10Total X A G 0 = 0 := rfl

theorem quad10_good {X A : Cert8Box} {G : Cert8Box → Cert8Box} {r : Cert8Box}
    (he : quad10Total X A G 16 = r) (h : Quad10Positive r) : Quad10Positive (quad10Total X A G 16) :=
  he.symm ▸ h

theorem quad10_bad {X A : Cert8Box} {G : Cert8Box → Cert8Box} {r : Cert8Box}
    (he : quad10Total X A G 16 = r) (h : Quad10Negative r) : Quad10Negative (quad10Total X A G 16) :=
  he.symm ▸ h

end Selection
