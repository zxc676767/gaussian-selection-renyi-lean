import Orbit11Strip

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u y : ℝ} {upper : Bool}

/-- On the lower side maximize the negative width. -/
def orbit11Signed (upper : Bool) (x : ℝ) := if upper then x else -x

def orbit11Encoded (upper : Bool) (k l m : ℕ) (α h u : ℝ) :=
  orbit11Encode (orbit11Signed upper (orbit11Track k l m α h u))

/-- All three integer indices have sum at most n. No angular equation
or unbounded search enters this threshold. -/
def orbit11Detected (upper : Bool) (n : ℕ) (α h y : ℝ) : Prop :=
  ∃ k l m : ℕ, Orbit11Strip upper n k l m h ∧
    0 < orbit11Length (fun u => y < orbit11Encoded upper k l m α h u)

def orbit11Answer (upper : Bool) (n : ℕ) (α h : ℝ) :=
  orbit11Signed upper (orbit11Decode (orbit11Length (orbit11Detected upper n α h)))

theorem orbit11_sign_sign (upper : Bool) (x : ℝ) :
    orbit11Signed upper (orbit11Signed upper x) = x := by
  cases upper <;> simp [orbit11Signed]

theorem orbit11_detected (ha : 1 < α) :
    orbit11Detected upper n α h y ↔
      ∃ k l m, Orbit11Strip upper n k l m h ∧
        ∃ u ∈ Ioo (0:ℝ) 1, y < orbit11Encoded upper k l m α h u := by
  unfold orbit11Detected
  refine exists_congr (fun k => exists_congr (fun l => exists_congr (fun m => ?_)))
  apply and_congr_right
  intro S
  have hc : ContinuousOn (orbit11Encoded upper k l m α h) (Ioo 0 1) := by
    apply orbit11_encode_cont.comp_continuousOn
    cases upper
    · exact (S.continuous ha).neg
    exact S.continuous ha
  exact orbit11_length_gt hc y

variable [NeZero n] {p : Fin n → ℝ}

theorem orbit11_answer (ha : 1 < α)
    (hm : ∀ q : Fin n → ℝ, Law q → entropy α q = h →
      orbit11Signed upper (gaussianWidth q) ≤ orbit11Signed upper (gaussianWidth p))
    (I : Orbit11Index n) (hI : I.allowed upper α h)
    (σ : Equiv.Perm (Fin n)) (he : p = I.law α h ∘ σ) :
    orbit11Answer upper n α h = gaussianWidth p := by
  have hc : orbit11Length (orbit11Detected upper n α h) =
      orbit11Encode (orbit11Signed upper (gaussianWidth p)) := by
    refine orbit11_length_cut (orbit11_encode _) (fun y _ => ?_)
    rw [orbit11_detected ha]
    constructor
    · rintro ⟨k,l,m,S,u,hu,hy⟩
      obtain ⟨hl,hh,hw⟩ := S.feasible ha hu
      have ht := hm _ hl hh
      rw [hw] at ht
      exact hy.trans_le (orbit11_encode_strict.monotone ht)
    intro hy
    obtain ⟨S,hu⟩ := I.strip hI
    refine ⟨_,_,_,S,I.u,hu,?_⟩
    rw [he,gaussianWidth_perm,I.value ha hI,← (I.track ha hI).2] at hy
    exact hy
  rw [orbit11Answer,hc,orbit11_decode,orbit11_sign_sign]

end Selection
