import Stable11Price
import List11Next

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n k d : ℕ} [NeZero n] [NeZero k] [NeZero d] {a e α h : ℝ}

theorem stable11_stop (ha : 1 < a) (hu : a ≤ α) (he : 0 < e) (hl : e ≤ h)
    (hb : h ≤ log k) (hn : stable11Limit k a e ≤ n)
    (hd : List11Dichotomy (n+1) α h) :
    orbit11Answer false (n+1) α h = orbit11Answer false n α h ∧
      Orbit11Supports false (n+1) α h = Orbit11Supports false n α h := by
  obtain ⟨hx,hc⟩ := max_le_iff.mp hn
  obtain ⟨hn,hk⟩ := max_le_iff.mp hx
  have hα := ha.trans_le hu
  have hh := he.trans_le hl
  have hh' := hb.trans (log_le_log (Nat.cast_pos.mpr (NeZero.pos k)) (by exact_mod_cast hk : (k:ℝ) ≤ n))
  have hu' : h < log (↑(n+1:ℕ)) := hh'.trans_lt
    (log_lt_log (Nat.cast_pos.mpr (NeZero.pos n)) (by exact_mod_cast Nat.lt_succ_self n))
  obtain ⟨q,⟨hq,hQ⟩,_⟩ := unique_Q (Nat.succ_pos n) hα hh hu'
  have ht : TwoPattern q 1 n := by simpa using hQ
  have hw := (stable11_old hα hh.le hb hk).trans_lt
    (stable11_price ha hu he hl (hc.trans (Nat.le_succ n)) hq ht)
  refine ⟨(list11_step hn hα hh hh' hd hq ht).trans (min_eq_left hw.le),?_⟩
  ext r
  rw [list11_next hn hα hh hh' hd hq ht]
  simp only [hw.le,hw.not_le,and_true,and_false,or_false]

omit [NeZero n] in
theorem stable11_stop_all (ha : 1 < a) (hu : a ≤ α) (he : 0 < e) (hl : e ≤ h)
    (hb : h ≤ log k) (hd : stable11Limit k a e ≤ d) (hn : d ≤ n)
    (ht : ∀ j : ℕ, List11Dichotomy (j+1) α h) :
    orbit11Answer false n α h = orbit11Answer false d α h ∧
      Orbit11Supports false n α h = Orbit11Supports false d α h := by
  induction n,hn using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ n hn ih =>
    haveI : NeZero n := ⟨(lt_of_lt_of_le (NeZero.pos d) hn).ne'⟩
    have hv := stable11_stop ha hu he hl hb (hd.trans hn) (ht n)
    exact ⟨hv.1.trans ih.1,hv.2.trans ih.2⟩

end Selection
