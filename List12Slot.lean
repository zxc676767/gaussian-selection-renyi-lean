import List12Endpoint
import Orbit11Benchmark

/-! One endpoint cost for each admissible support cardinality. -/
noncomputable section
open Real Set
namespace Selection
variable {n r k m : ℕ} {α h : ℝ}

def List12Slot (n : ℕ) (h : ℝ) (r : ℕ) : Prop :=
  0 < r ∧ r ≤ n ∧ (h = log r ∨ 0 < h ∧ h < log r)

theorem list12_slot_iff (hh : 0 < h) :
    List12Slot n h r ↔ ⌈exp h⌉₊ ≤ r ∧ r ≤ n := by
  constructor
  · rintro ⟨hr,hn,he⟩
    have hu : h ≤ log r := he.elim Eq.le (fun h => h.2.le)
    exact ⟨Nat.ceil_le.mpr ((le_log_iff_exp_le (Nat.cast_pos.mpr hr)).mp hu),hn⟩
  rintro ⟨hr,hn⟩
  have hpos : 0 < r := (endSupport_pos h).trans_le hr
  have hu := (le_log_iff_exp_le (Nat.cast_pos.mpr hpos)).mpr (Nat.ceil_le.mp hr)
  exact ⟨hpos,hn,hu.eq_or_lt.imp_right fun hlt => ⟨hh,hlt⟩⟩

theorem list12_slot_zero :
    List12Slot n 0 r ↔ r = 1 ∧ 1 ≤ n := by
  constructor
  · rintro ⟨hr,hn,h⟩
    have he := congrArg exp (h.resolve_right (fun h => lt_irrefl _ h.1))
    rw [exp_zero,exp_log (Nat.cast_pos.mpr hr)] at he
    have h1 : r = 1 := by exact_mod_cast he.symm
    exact ⟨h1,h1.symm.trans_le hn⟩
  rintro ⟨rfl,hn⟩
  exact ⟨by decide,hn,Or.inl (by simp)⟩

/-- At most two strict two-level endpoints can occur at a given size.
A uniform endpoint is stored only once. -/
def list12Endpoints (α h : ℝ) (r : ℕ) : ℝ :=
  if h = log r then orbit11UniformWidth r
  else if log (r-1 : ℕ) < h then
    min (orbit11Track 1 0 (r-1) α h (1/2)) (orbit11Track (r-1) 0 1 α h (1/2))
  else orbit11Track 1 0 (r-1) α h (1/2)

theorem List12Slot.realize (S : List12Slot n h r) (α : ℝ) :
    ∃ k m, Orbit11Strip false n k 0 m h ∧ k+0+m = r ∧
      list12Endpoints α h r = orbit11Track k 0 m α h (1/2) := by
  obtain ⟨hr,hn,he|⟨hh,hu⟩⟩ := S
  · refine ⟨r,0,⟨by omega,hr,Or.inl ⟨rfl,rfl,he⟩⟩,by omega,?_⟩
    simp [list12Endpoints,he,orbit11Track]
  have hr2 : 2 ≤ r := by
    by_contra! h
    rw [show r = 1 by omega,Nat.cast_one,log_one] at hu
    exact hh.not_le hu.le
  have hR : Orbit11Strip false n 1 0 (r-1) h := by
    refine ⟨by omega,by decide,Or.inr ⟨by omega,by simpa using hh,?_,?_⟩⟩
    · have eq : ((1:ℕ):ℝ)+(↑(0:ℕ):ℝ)+↑(r-1) = (r:ℝ) := by
        exact_mod_cast (show 1+0+(r-1) = r by omega)
      rw [eq];exact hu
    simp [Orbit11Row]
  rw [list12Endpoints,if_neg hu.ne]
  split
  next hlo =>
    rcases le_total (orbit11Track 1 0 (r-1) α h (1/2))
      (orbit11Track (r-1) 0 1 α h (1/2)) with hl|hl
    · exact ⟨1,r-1,hR,by omega,min_eq_left hl⟩
    have hL : Orbit11Strip false n (r-1) 0 1 h := by
      refine ⟨by omega,by omega,Or.inr ⟨by decide,hlo,?_,?_⟩⟩
      · have eq : (↑(r-1):ℝ)+(↑(0:ℕ):ℝ)+(↑(1:ℕ):ℝ) = (r:ℝ) := by
          exact_mod_cast (show r-1+0+1 = r by omega)
        rw [eq];exact hu
      simp [Orbit11Row]
    exact ⟨r-1,1,hL,by omega,min_eq_right hl⟩
  exact ⟨1,r-1,hR,by omega,rfl⟩

theorem Orbit11Strip.endpoint12 (S : Orbit11Strip false n k 0 m h) (α : ℝ) :
    List12Slot n h (k+0+m) ∧
      list12Endpoints α h (k+0+m) ≤ orbit11Track k 0 m α h (1/2) := by
  obtain ⟨hn,hk,⟨hm,_,he⟩|⟨hm,hl,hu,hc⟩⟩ := S
  · subst m
    refine ⟨⟨by omega,hn,Or.inl (by simpa using he)⟩,?_⟩
    simp [list12Endpoints,he,orbit11Track]
  have hh : 0 < h :=
    (log_nonneg (by exact_mod_cast hk : (1:ℝ) ≤ k)).trans_lt hl
  have hi : h < log (↑(k+0+m):ℝ) := by simpa only [Nat.cast_add] using hu
  refine ⟨⟨by omega,hn,Or.inr ⟨hh,hi⟩⟩,?_⟩
  rw [list12Endpoints,if_neg hi.ne]
  simp only [Orbit11Row,Bool.false_eq_true,if_false] at hc
  rcases hc.1 with rfl|rfl
  · rw [show 1+0+m-1=m by omega]
    split
    · exact min_le_left _ _
    exact le_rfl
  rw [show k+0+1-1=k by omega,if_pos hl]
  exact min_le_right _ _

end Selection
