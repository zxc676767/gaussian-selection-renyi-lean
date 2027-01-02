import Run18SpreadMinimum
import Run18SpreadConstant

/-! Simultaneous control of both optima. The original bound 1/2 can
be relaxed to 2/3. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q v : Fin n → ℝ} {i j k w : Fin n}
  {a h b E x z r u s t c d : ℝ}

def Spread18Both (n : ℕ) [NeZero n] (a h : ℝ) : Prop :=
  (∀ p : Fin n → ℝ, Orbit11Opt true a h p →
    ∃ x y z, Orbit11Levels p 1 1 (n-2) x y z) ∧ Spread18Minimum n a h

variable [NeZero n]

theorem spread18_simultaneous (hn : 3 ≤ n) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2))
    (hK : 10 ≤ bandtest18K h) (hE : regime18E n (bandtest18K h) ≤ 1/10)
    (hb : a-1 ≤ 1/37) (hg : Spread18Test n a h) :
    Spread18Both n a h := by
  have hu := (bandtest18_pos hh).trans_le (spread18_bracket hn ha hh)
  have hs := spread18_small ha (regime18_small hn hK hE).1.le hu hg
  exact ⟨fun _ => regime18_max hn ha hh hK hs,spread18_minimum ha hn hh hK hE hg hb⟩

theorem spread18_explicit (hn : 3 ≤ n) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2))
    (hK : 10 ≤ bandtest18K h) (hE : regime18E n (bandtest18K h) ≤ 1/10)
    (hu : (a-1)*bandtest18U n a h ≤ 2/3) :
    Spread18Both n a h := by
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨hp,hl⟩ := regime18_small hn hK hE
  have hl' : 30 ≤ bandtest18U n a h :=
    (show 30 ≤ bandtest18K h by linarith only [hn',hl]).trans (spread18_bracket hn ha hh)
  obtain ⟨hb,hg⟩ := spread18_constant ha hl' hu hp hE
  exact spread18_simultaneous hn ha hh hK hE hb hg

theorem proposition28_finite (hn : 3 ≤ n) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2))
    (hK : 10 ≤ bandtest18K h) (hE : regime18E n (bandtest18K h) ≤ 1/10)
    (hu : (a-1)*bandtest18U n a h ≤ 1/2) :
    Spread18Both n a h :=
  spread18_explicit hn ha hh hK hE (hu.trans (by norm_num))

end Selection
