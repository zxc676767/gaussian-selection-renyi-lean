import Run18PhaseVertexTargets

/-! The limiting vector is an actual law and has the announced two-level or uniform width, with the remaining coordinates padded by zeros. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M β H : ℝ}
variable {F G : ℝ → ℝ} {w : ℝ}
variable {upper : Bool}
open MeasureTheory
variable {r : ℕ}

def phasevertex18Law (α h : ℝ) (hn : k+l+m ≤ n) :=
  (Orbit11Block.canon hn).vector (phasevertex18X k l α h) (phasevertex18Y k l α h) 0

theorem phasevertex18_law [NeZero n] (ha : 1 < α) (hk : 0 < k) (hl : 0 < l)
    (lo : log k < h) (hh : h ≤ log ↑(k+l : ℕ)) (hn : k+l+m ≤ n) :
    Law (phasevertex18Law α h hn) ∧ entropy α (phasevertex18Law α h hn) = h ∧
      gaussianWidth (phasevertex18Law α h hn) = phasevertex18W k l α h := by
  rcases hh.eq_or_lt with he|he
  · have ht : 0 < k+l := by omega
    have hv : phasevertex18Law α h hn = orbit11Uniform n (k+l) := by
      ext i
      simp only [phasevertex18Law,Orbit11Block.canon_eval,phasevertex18X,phasevertex18Y,
        if_pos he,orbit11Uniform,rankedMass]
      split_ifs <;> first | rfl | omega
    obtain ⟨hp,hq⟩ := (orbit11_uniform_iff (n:=n) (p:=phasevertex18Law α h hn) ha ht).mpr
      ⟨by omega,he,hv⟩
    rw [phasevertex18W,if_pos he]
    exact ⟨hp.1,hp.2.1,orbit11_uniform_width ha hp ht hq⟩
  have S : Orbit11Shape k 0 l (1/2) := ⟨hk,hl,by norm_num,by norm_num⟩
  have hi : h < log ((k:ℝ)+((0:ℕ):ℝ)+l) := by simpa using he
  have hm : k+0+l ≤ n := by omega
  have hv : phasevertex18Law α h hn = orbit11Law α h (1/2) hm := by
    ext i
    simp only [phasevertex18Law,orbit11Law,Orbit11Block.ray,Orbit11Block.canon_eval,
      phasevertex18X,phasevertex18Y,if_neg he.ne,Nat.add_zero]
    split_ifs <;> rfl
  rw [hv,phasevertex18W,if_neg he.ne,orbit11Track,if_neg hl.ne',orbit11_direct_eq S ha lo hi]
  exact orbit11_arc_feasible S ha lo hi hm

end Selection
