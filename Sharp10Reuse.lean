import Sharp10Panel
import Sharp10IntGrid

/-! Each checked sample can be reused on both incident edges. The
calibration, which depends on two samples, is shared by all edges. -/
noncomputable section
namespace Selection

def sharp10OutK (r s : Sharp10Data) :=
  let d := cert8BoxMul (cert8BoxSub s.2.2 r.2.2) (cert8BoxConst (10^24))
  cert8BoxSub (cert8BoxMul (cert8BoxMul (cert8BoxConst 3)
    (cert8BoxSub (cert8BoxMul (cert8BoxConst 2) sharp10Gi) (cert8BoxConst 1))) sharp10C0i)
    (cert8BoxMul d sharp10IBi)

theorem sharp10_reuse_K {r s : Sharp10Data} {k : Cert8Box}
    (hr : sharp10Panels 0 55 = r) (hs : sharp10Panels (cert8BoxRat 1 (10^24)) 55 = s)
    (hk : sharp10OutK r s = k) : sharp10Ki = k := by
  rw [sharp10Ki,sharp10Di,(sharp10_panel_values hs).2.2,(sharp10_panel_values hr).2.2]
  exact hk

def sharp10OutF (k a : Cert8Box) (r : Sharp10Data) :=
  let A := r.1
  let B := r.2.1
  let C := r.2.2
  cert8BoxMul (cert8BoxSub (cert8BoxMul A C) (cert8BoxMul sharp10Gi (cert8BoxPow B 2)))
    (cert8BoxSub (cert8BoxConst 1)
      (cert8BoxMul (cert8BoxMul (cert8BoxPow a 2) (cert8BoxRat 1 2)) k)) +
    cert8BoxMul a (cert8BoxMul k (cert8BoxMul A B))

def sharp10OutM (r : Sharp10Data) :=
  let A := r.1
  let B := r.2.1
  let C := r.2.2
  cert8BoxMul (cert8BoxConst 4) A + B + cert8BoxPow B 2 + cert8BoxMul A C +
    cert8BoxMul (cert8BoxMul (cert8BoxConst 2) B) C + cert8BoxRat 1 (10^40)

def sharp10OutT (a b : Cert8Box) (s : Sharp10Data) :=
  cert8BoxMul (cert8BoxMul (sharp10OutM s) (cert8BoxPow (cert8BoxSub b a) 2))
    (cert8BoxRat 1 8) + cert8BoxRat 1 (10^15)

def sharp10Run (k a b : Cert8Box) (r s : Sharp10Data) : Bool :=
  decide ((cert8BoxConst (-3)).2 ≤ a.1 ∧ a.2 ≤ b.1 ∧ b.2 ≤ (cert8BoxConst 3).1 ∧
    (sharp10OutT a b s).2 ≤ (sharp10OutF k a r).1 ∧
    (sharp10OutT a b s).2 ≤ (sharp10OutF k b s).1)

theorem sharp10_reuse {k a b : Cert8Box} {r s : Sharp10Data}
    (hk : sharp10Ki = k) (ha : sharp10Panels a 55 = r) (hb : sharp10Panels b 55 = s)
    (hc : sharp10Run k a b r s = true) : Sharp10Check a b := by
  obtain ⟨ha1,ha2,ha3⟩ := sharp10_panel_values ha
  obtain ⟨hb1,hb2,hb3⟩ := sharp10_panel_values hb
  simp only [Sharp10Check,sharp10Threshold,sharp10Mi,sharp10Fi,hk,ha1,ha2,ha3,hb1,hb2,hb3]
  unfold sharp10Run at hc
  exact of_decide_eq_true hc

end Selection
