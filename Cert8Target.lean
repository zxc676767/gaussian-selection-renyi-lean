import Cert8Box
import Cert8Rational

/-! The angular argument and the comparison target are both enclosed
directly from certified integer recurrences. -/
namespace Selection

def cert8AngleBox (j : ℕ) : Cert8Box :=
  let n := 3*(cert8Phase ((2*j+1)%1536)).1
  cert8BoxDiv ((n-3*10^7)*cert8DenX) ((n+3*10^7)*cert8DenX) cert8Den

def cert8Target (i : Fin 31) (j : ℕ) : Cert8Box :=
  cert8BoxRat (cert8Entry (cert8Long i.val) j + 5*(cert8Den:ℤ)*10^22)
    ((cert8Den:ℤ)*10^40)

def cert8Within (a b : Cert8Box) : Bool :=
  a.2 - b.1 ≤ 9*10^64 && b.2 - a.1 ≤ 9*10^64

theorem cert8_angle_box (j : ℕ) :
    Cert8In (cert8AngleBox j) (3*Real.cos (zoneAngle 384 j)) := by
  have h := cert8_argument j
  let z := (cert8Phase ((2*j+1)%1536)).1
  change |3*Real.cos (zoneAngle 384 j)-3*((z:ℝ)/cert8Den)| ≤ _ at h
  rw [abs_le] at h
  apply cert8_box_div (by norm_num [cert8Den] : (0:ℤ) < cert8Den)
  · change (↑((3*z-3*10^7)*cert8DenX:ℤ):ℝ) ≤ _
    push_cast
    norm_num [cert8DenX,cert8Den] at h ⊢
    linarith only [h]
  change _ ≤ (↑((3*z+3*10^7)*cert8DenX:ℤ):ℝ)
  push_cast
  norm_num [cert8DenX,cert8Den] at h ⊢
  linarith only [h]

theorem cert8_target (i : Fin 31) (j : ℕ) :
    Cert8In (cert8Target i j) (cert8Rational i j) := by
  let z := cert8Entry (cert8Long i.val) j
  have h := cert8_box_rat (z+5*(cert8Den:ℤ)*10^22)
    ((cert8Den:ℤ)*10^40) (by norm_num [cert8Den])
  unfold cert8Rational
  change Cert8In _ ((z:ℝ)/cert8Den/10^40+5/10^18)
  convert h using 1
  push_cast
  norm_num [cert8Den]
  ring

theorem cert8_within {a b : Cert8Box} {x y : ℝ}
    (ha : Cert8In a x) (hb : Cert8In b y) (h : cert8Within a b = true) :
    |x-y| ≤ 9/10^36 := by
  simp only [cert8Within,Bool.and_eq_true,decide_eq_true_eq] at h
  have h1 : (a.2:ℝ)-b.1 ≤ 9*10^64 := by exact_mod_cast h.1
  have h2 : (b.2:ℝ)-a.1 ≤ 9*10^64 := by exact_mod_cast h.2
  norm_num [Cert8In,cert8DenX] at ha hb
  rw [abs_le]
  constructor <;> linarith only [ha,hb,h1,h2]

theorem cert8_node_close {a : Cert8Box} (i : Fin 31) (j : Fin 384)
    (ha : Cert8In a (gridFixedTable (zoneJobAt i.castSucc) j.val))
    (h : cert8Within a (cert8Target i j.val) = true) :
    Cert8TightNode i j := by
  unfold Cert8TightNode
  apply (abs_sub_le _ (cert8Rational i j.val) _).trans
  rw [abs_sub_comm (cert8Rational i j.val)]
  exact (add_le_add (cert8_within ha (cert8_target i j.val) h)
    (cert8_rational i _)).trans (by norm_num)

end Selection
