import Class15Cap
import Class15Closed

noncomputable section
open Set Real
namespace Selection
variable {n r s : ℕ} [NeZero n] {α h : ℝ}

/-- A single finite comparison range independent of the order, entropy
and ambient dimension. Equality of costs is deliberately allowed. -/
def Cut15Test (n : ℕ) (α h : ℝ) :=
  List12Third α h ∧ List12Win (min n cap15Size) α h 3

theorem cut15_iff (ha : 1 < α) :
    Orbit11Exception n α h ↔ Cut15Test n α h := by
  unfold Cut15Test
  rcases le_total n cap15Size with hle|hle
  · rw [min_eq_left hle]
    exact list12_exception_iff ha
  rw [min_eq_right hle]
  haveI : NeZero cap15Size := ⟨by have := cap15_three; omega⟩
  exact (cap15_stable triad12_closed ha le_rfl hle).trans (list12_exception_iff ha)

theorem cut15_pure (ha : 1 < α) :
    List12PureHyp n α h ↔ ¬Cut15Test n α h := by
  rw [←cut15_iff ha]
  constructor
  · rintro H ⟨p,hp,h3⟩
    exact h3.not_le (H p hp.1 hp.2.1 hp.2.2)
  intro H p hp he hm
  exact le_of_not_gt (fun hc => H ⟨p,⟨hp,he,hm⟩,hc⟩)

omit [NeZero n] in
theorem cut15_down (w : List12Win n α h r) (hr : r ≤ s) (hs : s ≤ n) :
    List12Win s α h r :=
  ⟨⟨w.1.1,hr,w.1.2.2⟩,fun t ht => w.2 t ⟨ht.1,ht.2.1.trans hs,ht.2.2⟩⟩

theorem cut15_interval (ha : 1 < α) (e : Orbit11Exception n α h)
    [NeZero s] (hl : 3 ≤ s) (hu : s ≤ n) : Orbit11Exception s α h := by
  obtain ⟨h3,hw⟩ := (list12_exception_iff ha).mp e
  exact (list12_exception_iff ha).mpr ⟨h3,cut15_down hw hl hu⟩

theorem cut15_laws (ha : 1 < α) (hc : ¬Cut15Test n α h) {p : Fin n → ℝ} :
    Orbit11Opt false α h p ↔
      ∃ k m, ∃ S : Orbit11Strip false n k 0 m h,
        List12Best n α h (k+0+m) ∧
        orbit11Track k 0 m α h (1/2) = list12Endpoints α h (k+0+m) ∧
        ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h (1/2) S.1 ∘ σ :=
  list12_pure_iff ((cut15_pure ha).mpr hc) ha

end Selection
