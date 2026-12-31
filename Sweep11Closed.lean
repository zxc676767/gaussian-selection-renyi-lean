import Sweep11End
import Bound11Closed
import Cone11Region
import Triad11Band
import Triad11Floor
import Inter11Fourteen
import Triad11Narrow

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open SharpGap
variable {α h : ℝ} {n : ℕ} [NeZero n] {p : Fin n → ℝ}

def sweep11Left : ℝ := 1+1/14
def sweep11Right : ℝ := triadOrder-4.5/10^14

/-- A common necessary window for all local minima with three levels. -/
theorem gaussian_sweep11_local (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p)
    (h3 : 2 < (positiveMasses p).card) :
    α ∈ Ioo sweep11Left sweep11Right ∧
    h ∈ Ioo (binary10Edge α (4/5)) (log 3-0.00000036) ∧ Cone11Window α h p := by
  have ht : α < triadOrder := lt_of_not_ge fun ht =>
    h3.not_le (gaussian_bound11_faces ht hp he (Or.inl hm))
  have hu : α ≤ 1.25 := by linarith only [ht,triad_interval.2]
  obtain ⟨v,hs⟩ := curve10_face_solution ha hp he hm
  have hl : sweep11Left < α := by
    by_contra! h
    exact h3.not_le (hs.inter11_fourteen ha (by unfold sweep11Left at h;linarith only [h]) hm)
  obtain ⟨hr,hhigh⟩ := gaussian_triad11_narrow sharp10_matches ha hu hp he hm h3
  exact ⟨⟨hl,hr⟩,⟨lt_of_not_ge fun h =>
      h3.not_le (gaussian_triad11_low_entropy ha hu hp he h hm),hhigh⟩,
      gaussian_cone11_window ha hu hp he hm h3⟩

theorem gaussian_sweep11_limits (ha : 1 < α) (ho : Orbit11Obstacle α h) :
    α ∈ Ioo sweep11Left sweep11Right ∧
    h ∈ Ioo (binary10Edge α (4/5)) (log 3-0.00000036) ∧ Orbit11Exception 3 α h := by
  have ho' := ho
  obtain ⟨d,hd,p,⟨hp,he,hm⟩,h3⟩ := ho
  letI := hd
  have hl : IsLocalMinOn gaussianWidth (full10Face α h p) p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  obtain ⟨hh,hx,_⟩ := gaussian_sweep11_local ha hp he hl h3
  have hu : α ≤ 1.25 := by
    have hr := hh.2
    unfold sweep11Right at hr
    linarith only [hr,triad_interval.2]
  exact ⟨hh,hx,(sweep11_transfer ha hu).mp ho'⟩

theorem gaussian_sweep11_three (ha : 1 < α) :
    Orbit11Obstacle α h ↔ Orbit11Exception 3 α h :=
  ⟨fun ho => (gaussian_sweep11_limits ha ho).2.2,fun ho => ⟨3,inferInstance,ho⟩⟩

theorem gaussian_sweep11_test (ha : 1 < α) :
    Orbit11Obstacle α h ↔ h ∈ Ioo 0 (log 3) ∧
      ∃ u ∈ Ioo (0:ℝ) 1, orbit11Track 1 1 1 α h u ≤ orbit11End3 α h := by
  apply sweep11_end ha
  intro hu ho
  have hr := (gaussian_sweep11_limits ha ho).1.2
  unfold sweep11Right at hr
  linarith only [hu,hr,triad_interval.2]

/-- An equality test for the full all-orders conjecture. -/
theorem gaussian_sweep11_all :
    Orbit11TwoOn (Ioi 1) ↔ sweep11Total sweep11Left sweep11Right = 0 := by
  have hl : 1 < sweep11Left := by norm_num [sweep11Left]
  have hh : sweep11Left ≤ sweep11Right := by
    unfold sweep11Left sweep11Right
    linarith only [triad_interval.1]
  have hr : sweep11Right ≤ 1.25 := by
    unfold sweep11Right
    linarith only [triad_interval.2]
  apply sweep11_cut hl hh hr
  · rw [orbit11_two_no_obstacle]
    rintro ⟨α,hα,h,ho⟩
    exact (gaussian_sweep11_limits hα.1 ho).1.1.not_le hα.2.le
  rw [orbit11_two_no_obstacle]
  rintro ⟨α,hα,h,ho⟩
  have ha := (hl.trans_le hh).trans (mem_Ioi.mp hα)
  exact (gaussian_sweep11_limits ha ho).1.2.not_le (mem_Ioi.mp hα).le

theorem gaussian_sweep11_separate :
    Orbit11TwoOn (Ioi 1) ↔
      ∀ α ∈ Ioo sweep11Left sweep11Right,
        ∀ h ∈ Ioo (binary10Edge α (4/5)) (log 3-0.00000036), 0 < h →
        ∀ u ∈ Ioo (0:ℝ) 1, orbit11End3 α h < orbit11Track 1 1 1 α h u := by
  rw [orbit11_two_no_obstacle]
  have hl : 1 < sweep11Left := by norm_num [sweep11Left]
  constructor
  · intro hall α ha h hh h0 u hu
    have hp := hl.trans ha.1
    by_contra! hb
    exact hall ⟨α,hp,h,(gaussian_sweep11_test hp).mpr
      ⟨⟨h0,by linarith only [hh.2]⟩,u,hu,hb⟩⟩
  rintro hall ⟨α,ha,h,ho⟩
  obtain ⟨ha',hh,_⟩ := gaussian_sweep11_limits ha ho
  obtain ⟨h0,u,hu,hb⟩ := (gaussian_sweep11_test ha).mp ho
  exact (hall α ha' h hh h0.1 u hu).not_le hb

end Selection
