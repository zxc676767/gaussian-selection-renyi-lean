import Stable11Transition
import List11Closed
import Rank8Stable

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n k d : ℕ} [NeZero n] [NeZero k] [NeZero d] {a e α h : ℝ}

omit [NeZero n] in
theorem gaussian_stable11 (ha : 1 < a) (hu : a ≤ α) (he : 0 < e) (hl : e ≤ h)
    (hb : h ≤ log k) (hd : stable11Limit k a e ≤ d) (hn : d ≤ n) :
    orbit11Answer false n α h = orbit11Answer false d α h ∧
      Orbit11Supports false n α h = Orbit11Supports false d α h :=
  stable11_stop_all ha hu he hl hb hd hn (fun _ => gaussian_list11_few (ha.trans_le hu))

theorem gaussian_stable11_laws (ha : 1 < a) (hu : a ≤ α) (he : 0 < e) (hl : e ≤ h)
    (hb : h ≤ log k) (hd : stable11Limit k a e ≤ d) (hn : d ≤ n)
    {p : Fin n → ℝ} (hp : Law p) (hf : entropy α p = h) :
    Orbit11Opt false α h p ↔
      ∃ q : Fin d → ℝ, Orbit11Opt false α h q ∧ SameMasses p q := by
  have hα := ha.trans_le hu
  obtain ⟨hw,hs⟩ := gaussian_stable11 ha hu he hl hb hd hn
  constructor
  · intro ho
    have ht := (orbit11_supports_iff hα).mpr ⟨p,ho,rfl⟩
    rw [hs] at ht
    obtain ⟨r,hr,heq⟩ := (orbit11_supports_iff hα).mp ht
    have hc : (positiveSupport p).card ≤ d := by
      rw [← heq]
      simpa using (positiveSupport r).card_le_univ
    obtain ⟨q,hq,heq⟩ := rank_copy hp hc
    have hf' := (heq.entropy_eq hp hq hα).symm.trans hf
    have hq' := (heq.width_eq hp hq).symm.trans
      (((orbit11_min_test hα hp hf).mp ho.2.2).trans hw)
    exact ⟨q,⟨hq,hf',(orbit11_min_test hα hq hf').mpr hq'⟩,heq⟩
  rintro ⟨q,ho,heq⟩
  have hq := (orbit11_min_test hα ho.1 ho.2.1).mp ho.2.2
  exact ⟨hp,hf,(orbit11_min_test hα hp hf).mpr
    ((heq.width_eq hp ho.1).trans (hq.trans hw.symm))⟩

theorem gaussian_stable11_exception (ha : 1 < a) (hu : a ≤ α) (he : 0 < e) (hl : e ≤ h)
    (hb : h ≤ log k) (hd : stable11Limit k a e ≤ d) (hn : d ≤ n) :
    Orbit11Exception n α h ↔ Orbit11Exception d α h := by
  have hα := ha.trans_le hu
  have hd' : 3 ≤ d := (le_max_left 3 k).trans ((max_le_iff.mp hd).1)
  rw [gaussian_list11_exception (n := n) hα,gaussian_list11_exception (n := d) hα,
    (gaussian_stable11 ha hu he hl hb hd hn).1]
  simp only [hd',hd'.trans hn,true_and]

end Selection
