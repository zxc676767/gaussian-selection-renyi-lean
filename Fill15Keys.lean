import Fill15Table

noncomputable section
open Set Real
namespace Selection

/- Positive codes are support sizes. Zero distinguishes the extra
orientation at the first admissible support, when it is distinct. -/
def fill15Code (k m : ℕ) : ℕ :=
  if m = 1 ∧ 1 < k then 0 else k+0+m

def fill15Read (h : ℝ) (j : ℕ) : ℕ × ℕ :=
  if j = 0 then (⌈exp h⌉₊-1,1)
  else if h = log j then (j,0) else (1,j-1)

variable {n k m i j : ℕ} {h α : ℝ}

theorem fill15_small (S : Orbit11Strip false n k 0 m h) (hm : m = 1) :
    ⌈exp h⌉₊ = k+0+m ∧ h < log (↑(k+0+m):ℝ) := by
  obtain ⟨_,hk,H⟩ := S
  rcases H with ⟨hz,_⟩|⟨_,hl,hu,_⟩
  · omega
  have ht : h < log (↑(k+0+m):ℝ) := by simpa only [Nat.cast_add] using hu
  have h1 := Nat.lt_ceil.mpr ((log_lt_iff_lt_exp (Nat.cast_pos.mpr hk)).mp hl)
  have h2 := Nat.ceil_le.mpr ((le_log_iff_exp_le
    (Nat.cast_pos.mpr (show 0 < k+0+m by omega))).mp ht.le)
  exact ⟨by omega,ht⟩

theorem fill15_read (S : Orbit11Strip false n k 0 m h) :
    fill15Read h (fill15Code k m) = (k,m) := by
  have hk := S.2.1
  have hp : k+0+m ≠ 0 := by omega
  by_cases he : m = 1 ∧ 1 < k
  · rw [fill15Code,if_pos he,fill15Read,if_pos rfl,(fill15_small S he.1).1]
    exact Prod.ext (by dsimp; omega) he.1.symm
  rw [fill15Code,if_neg he,fill15Read,if_neg hp]
  rcases S.2.2 with ⟨hm,_,ht⟩|⟨_,_,hu,hc⟩
  · simp [hm,ht]
  have ht : h < log (↑(k+0+m):ℝ) := by simpa only [Nat.cast_add] using hu
  simp only [Orbit11Row,Bool.false_eq_true,if_false] at hc
  rw [if_neg ht.ne]
  apply Prod.ext <;> dsimp <;> omega

def Fill15Row (n : ℕ) (α h : ℝ) (k m : ℕ) : Prop :=
  Orbit11Strip false n k 0 m h ∧ Fill15Win n α h (k+0+m) ∧
    orbit11Track k 0 m α h (1/2) = list12Endpoints α h (k+0+m)

def Fill15Hit (n : ℕ) (α h : ℝ) (j : ℕ) : Prop :=
  let t := fill15Read h j
  fill15Code t.1 t.2 = j ∧ Fill15Row n α h t.1 t.2

theorem fill15_hit (S : Orbit11Strip false n k 0 m h) :
    Fill15Hit n α h (fill15Code k m) ↔ Fill15Row n α h k m := by
  simp [Fill15Hit,fill15_read S]

def fill15Top (n : ℕ) (α h : ℝ) := min n (band15Cap α h)

theorem fill15_range (ht : Fill15Hit n α h j) :
    (j = 0 ∧ 3 ≤ ⌈exp h⌉₊ ∧ h < log ⌈exp h⌉₊ ∧ Fill15Win n α h ⌈exp h⌉₊) ∨
      (0 < j ∧ Fill15Win n α h j) := by
  obtain ⟨e,S,w,_⟩ := ht
  rw [← e,fill15Code]
  split
  next hex =>
    obtain ⟨he,hl⟩ := fill15_small S hex.1
    rw [he]
    exact Or.inl ⟨rfl,by omega,hl,w⟩
  exact Or.inr ⟨w.1.1,w⟩

open Classical in
def fill15Keys (n : ℕ) (α h : ℝ) : Finset ℕ :=
  (Finset.range (fill15Top n α h+1)).filter (Fill15Hit n α h)

theorem fill15_key : j ∈ fill15Keys n α h ↔ Fill15Hit n α h j := by
  classical
  rw [fill15Keys,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  refine ⟨fun t => t.2,fun t => ⟨?_,t⟩⟩
  rcases fill15_range t with ⟨rfl,_⟩|⟨_,w⟩
  · exact Nat.zero_le _
  exact w.1.2.1

end Selection