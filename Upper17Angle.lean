import Upper16Finite
import Orbit11UniqueRay
import Orbit11Ranks

noncomputable section
open Set Real
namespace Selection

variable {n k l m : ℕ} {α h u v : ℝ}

/-- The angular coordinate is redundant precisely on rows with no middle block. -/
theorem upper17_empty (H : k+0+m ≤ n) (α h u v : ℝ) :
    orbit11Point α h u H = orbit11Point α h v H := by
  have hv : orbit11Direct k 0 m α h u = orbit11Direct k 0 m α h v := by
    simp [orbit11Direct,orbit11Power,orbit11A,orbit11C,orbit11J,orbit11D]
  have hb := Finset.card_eq_zero.mp (Orbit11Block.canon H).cardB
  by_cases hm : m = 0
  · simp only [orbit11Point,if_pos hm]
  funext i
  simp [orbit11Point,hm,hv,Orbit11Block.ray,Orbit11Block.vector,hb,orbit11A,orbit11C,
    orbit11J,orbit11D]

theorem upper17_shape (hh : h ∈ Ioo 0 (log n))
    (hr : (k,l) ∈ fill15UpperRows n h) (hu : u ∈ Ioo (0:ℝ) 1) :
    Orbit11Shape k l (n-(k+l)) u ∧ log k < h ∧ h < log ((k:ℝ)+l+(n-(k+l):ℕ)) := by
  obtain ⟨S,hn⟩ := (fill15_slots hh.2).mpr ⟨hr,rfl⟩
  rcases S.2.2 with ⟨hm,hl,he⟩|⟨hm,lo,hi,_⟩
  · rw [show n = k by omega] at hh
    exact (hh.2.ne he).elim
  exact ⟨⟨S.2.1,hm,hu.1,hu.2⟩,lo,hi⟩

theorem upper17_levels (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hr : (k,l) ∈ fill15UpperRows n h) (H : k+l+(n-(k+l)) ≤ n) (hu : u ∈ Ioo (0:ℝ) 1) :
    ∃ x y z, Orbit11Levels (orbit11Point α h u H) k l (n-(k+l)) x y z := by
  obtain ⟨R,lo,hi⟩ := upper17_shape hh hr hu
  rw [orbit11Point,if_neg R.right.ne',orbit11_direct_eq R ha lo hi]
  obtain ⟨hz,hy,hx⟩ := R.ordered (R.scale ha lo hi).1
  exact ⟨_,_,_,(Orbit11Block.canon H).levels R.left R.right hz hy hx⟩

variable [NeZero n]

theorem upper17_inj (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hr : (k,l) ∈ fill15UpperRows n h) (hl : 0 < l) (H : k+l+(n-(k+l)) ≤ n) :
    InjOn (fun u => orbit11Point α h u H) (Ioo (0:ℝ) 1) := by
  intro u hu v hv he
  obtain ⟨R,lo,hi⟩ := upper17_shape hh hr hu
  obtain ⟨S,_,_⟩ := upper17_shape hh hr hv
  simp only [orbit11Point,if_neg R.right.ne',orbit11_direct_eq R ha lo hi,
    orbit11_direct_eq S ha lo hi] at he
  exact ((Orbit11Block.canon H).ray_inj R S (R.scale ha lo hi).1 he).2 hl

end Selection