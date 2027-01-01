import Seed18Near

/-! Three-coordinate variations in an arbitrary ambient dimension. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} {p c : Fin n → ℝ} {i j k : Fin n} {d s t T : ℝ}

structure Grow18Face (p : Fin n → ℝ) (i j k : Fin n) : Prop where
  law : Law p
  ij : i ≠ j
  pi' : 0 < p i
  pj : 0 < p j
  pk : p k = 0

def grow18Q (p : Fin n → ℝ) (i j k : Fin n) (d s : ℝ) (l : Fin n) :=
  if l = i then p i+d else if l = j then p j-d-s else if l = k then s else p l

theorem Grow18Face.ik (H : Grow18Face p i j k) : i ≠ k :=
  fun h => H.pi'.ne' ((congrArg p h).trans H.pk)

theorem Grow18Face.jk (H : Grow18Face p i j k) : j ≠ k :=
  fun h => H.pj.ne' ((congrArg p h).trans H.pk)

theorem Grow18Face.sum (H : Grow18Face p i j k) (d s : ℝ) (F : Fin n → ℝ → ℝ) :
    ∑ l, F l (grow18Q p i j k d s l) = (∑ l, F l (p l)) +
      (F i (p i+d) - F i (p i)) + (F j (p j-d-s) - F j (p j)) +
      (F k s - F k 0) := by
  have h (l : Fin n) : F l (grow18Q p i j k d s l) = F l (p l) +
      (if l = i then F i (p i+d) - F i (p i) else 0) +
      (if l = j then F j (p j-d-s) - F j (p j) else 0) +
      (if l = k then F k s - F k 0 else 0) := by
    by_cases hi : l = i
    · subst l
      simp [grow18Q,H.ij,H.ik]
    by_cases hj : l = j
    · subst l
      simp [grow18Q,hi,H.jk]
    by_cases hk : l = k
    · subst l
      simp [grow18Q,hi,hj,H.pk]
    simp [grow18Q,hi,hj,hk]
  simp_rw [h]
  simp [Finset.sum_add_distrib]

theorem Grow18Face.move (H : Grow18Face p i j k) (hd : 0 < d) (hs : 0 < s)
    (ht : d+s < p j) : Law (grow18Q p i j k d s) := by
  constructor
  · intro l
    unfold grow18Q
    split_ifs
    · exact (add_pos H.pi' hd).le
    · linarith only [ht]
    · exact hs.le
    exact H.law.1 _
  have h := H.sum d s (fun _ x => x)
  rw [h,H.law.2]
  ring

theorem Grow18Face.active (H : Grow18Face p i j k) (l : Fin n)
    (hl : 0 < grow18Q p i j k d s l) (hne : l ≠ k) : 0 < p l := by
  by_cases hi : l = i
  · exact hi.symm ▸ H.pi'
  by_cases hj : l = j
  · exact hj.symm ▸ H.pj
  simpa [grow18Q,hi,hj,hne] using hl

theorem Grow18Face.entropy (H : Grow18Face p i j k) (d s : ℝ) :
    seed18Sum (grow18Q p i j k d s) - seed18Sum p =
      (p i+d)*log (p i+d) + (p j-d-s)*log (p j-d-s) -
        (p i*log (p i)+p j*log (p j)) + s*log s := by
  have h := H.sum d s (fun _ x => x*log x)
  rw [seed18Sum,seed18Sum,h]
  ring

def grow18Shift (c : Fin n → ℝ) (j k : Fin n) (T : ℝ) (l : Fin n) :=
  if l = k then c j - T else c l

theorem Grow18Face.price (H : Grow18Face p i j k) (c : Fin n → ℝ) (d s t T : ℝ) :
    (∑ l, grow18Q p i j k d s l * grow18Shift (bump c i t) j k T l) =
      (∑ l, p l*c l) + t*p i + d*(c i-c j+t) - s*T := by
  let v := grow18Shift (bump c i t) j k T
  have h := H.sum d s (fun l x => x * v l)
  have aux (l) : p l * v l = p l*c l + if l = i then t*p i else 0 := by
    by_cases e : l = i
    · subst l
      simp [v,grow18Shift,H.ik,bump]
      ring
    by_cases ek : l = k
    · subst l
      simp [H.pk,e]
    simp [v,grow18Shift,ek,bump,e]
  have hsum : ∑ l, p l * v l = (∑ l, p l*c l) + t*p i := by
    simp_rw [aux]
    simp [Finset.sum_add_distrib]
  rw [hsum] at h
  change (∑ l, grow18Q p i j k d s l * v l) = _
  rw [h]
  simp only [v,grow18Shift,H.ik,H.jk,if_false,if_true,bump,H.ij.symm]
  ring

end Selection
