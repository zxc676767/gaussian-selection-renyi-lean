import Wr9Cubic
import Wr9Quad
import Wr9Last
import MillsDeterminant

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

theorem wr9_v_increasing : StrictMono millsV := strictMono_of_deriv_pos fun t => by
  rw [(millsV_deriv t).deriv]
  exact mul_pos (gaussianOmega_pos _) (millsQ_pos _)

theorem wr9_piece_cont (u : List ℤ) : Continuous (fun x => wr9 (millsV x) u) :=
  (wr9_cont u).comp (continuous_iff_continuousAt.mpr fun x => (millsV_deriv x).continuousAt)

theorem wr9_lcont : Continuous millsL :=
  continuous_iff_continuousAt.mpr fun x => (millsL_deriv x).continuousAt

def wr9F3 (x : ℝ) := wr9 (millsV x) wr9G


def wr9F0 (x : ℝ) := (wr9 (millsV x) wr9P00*(millsL x ^ 2)^0 + wr9 (millsV x) wr9P01*(millsL x ^ 2)^1 + wr9 (millsV x) wr9P02*(millsL x ^ 2)^2 + wr9 (millsV x) wr9P03*(millsL x ^ 2)^3)
def wr9b0 (x : ℝ) := (wr9 (millsV x) wr9Q00 + wr9 (millsV x) wr9Q01*(millsL x ^ 2))
def wr9a0 (x : ℝ) := wr9 (millsV x) wr9A0 * millsL x
def wr9c0 (x : ℝ) := wr9 (millsV x) wr9C0
def wr9F1 (x : ℝ) := (wr9 (millsV x) wr9P10*(millsL x ^ 2)^0 + wr9 (millsV x) wr9P11*(millsL x ^ 2)^1 + wr9 (millsV x) wr9P12*(millsL x ^ 2)^2)
def wr9b1 (x : ℝ) := (wr9 (millsV x) wr9Q10 + wr9 (millsV x) wr9Q11*(millsL x ^ 2))
def wr9a1 (x : ℝ) := wr9 (millsV x) wr9A1 * millsL x
def wr9c1 (x : ℝ) := wr9 (millsV x) wr9C1
def wr9F2 (x : ℝ) := (wr9 (millsV x) wr9P20*(millsL x ^ 2)^0 + wr9 (millsV x) wr9P21*(millsL x ^ 2)^1)
def wr9b2 (x : ℝ) := (wr9 (millsV x) wr9Q20 + wr9 (millsV x) wr9Q21*(millsL x ^ 2))
def wr9a2 (x : ℝ) := wr9 (millsV x) wr9A2 * millsL x
def wr9c2 (x : ℝ) := wr9 (millsV x) wr9C2

theorem wr9_has_0 (x : ℝ) :
    HasDerivAt wr9F0 (((1-millsV x)*((millsL x)^2-millsV x)*
      (wr9 (millsV x) (wr9Der wr9P00)*(millsL x ^ 2)^0 + wr9 (millsV x) (wr9Der wr9P01)*(millsL x ^ 2)^1 + wr9 (millsV x) (wr9Der wr9P02)*(millsL x ^ 2)^2 + wr9 (millsV x) (wr9Der wr9P03)*(millsL x ^ 2)^3)
        + 2*(millsL x)^2*millsV x*(1*wr9 (millsV x) wr9P01*(millsL x ^ 2)^0 + 2*wr9 (millsV x) wr9P02*(millsL x ^ 2)^1 + 3*wr9 (millsV x) wr9P03*(millsL x ^ 2)^2))/millsL x) x := by
  have hd := ((((((wr9_diff (millsV x) wr9P00).comp x (millsV_deriv x)).mul (((millsL_deriv x).pow 2).pow 0)).add
    (((wr9_diff (millsV x) wr9P01).comp x (millsV_deriv x)).mul (((millsL_deriv x).pow 2).pow 1))).add
    (((wr9_diff (millsV x) wr9P02).comp x (millsV_deriv x)).mul (((millsL_deriv x).pow 2).pow 2))).add
    (((wr9_diff (millsV x) wr9P03).comp x (millsV_deriv x)).mul (((millsL_deriv x).pow 2).pow 3)))
  convert hd using 1
  rw [div_eq_iff (millsL_pos x).ne']
  unfold millsQ
  simp only [pow_zero,pow_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_mul,mul_zero,zero_add]
  simp only [Function.comp_apply,millsV]
  ring

theorem wr9_eq_0 (x : ℝ) :
    wr9a0 x * deriv wr9F0 x = wr9b0 x * wr9F0 x + wr9c0 x * wr9F1 x := by
  rw [wr9a0,(wr9_has_0 x).deriv,mul_assoc,mul_div_cancel₀ _ (millsL_pos x).ne']
  exact wr9_algebra_0 (millsL x ^ 2) (millsV x)


theorem wr9_has_1 (x : ℝ) :
    HasDerivAt wr9F1 (((1-millsV x)*((millsL x)^2-millsV x)*
      (wr9 (millsV x) (wr9Der wr9P10)*(millsL x ^ 2)^0 + wr9 (millsV x) (wr9Der wr9P11)*(millsL x ^ 2)^1 + wr9 (millsV x) (wr9Der wr9P12)*(millsL x ^ 2)^2)
        + 2*(millsL x)^2*millsV x*(1*wr9 (millsV x) wr9P11*(millsL x ^ 2)^0 + 2*wr9 (millsV x) wr9P12*(millsL x ^ 2)^1))/millsL x) x := by
  have hd := (((((wr9_diff (millsV x) wr9P10).comp x (millsV_deriv x)).mul (((millsL_deriv x).pow 2).pow 0)).add
    (((wr9_diff (millsV x) wr9P11).comp x (millsV_deriv x)).mul (((millsL_deriv x).pow 2).pow 1))).add
    (((wr9_diff (millsV x) wr9P12).comp x (millsV_deriv x)).mul (((millsL_deriv x).pow 2).pow 2)))
  convert hd using 1
  rw [div_eq_iff (millsL_pos x).ne']
  unfold millsQ
  simp only [pow_zero,pow_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_mul,mul_zero,zero_add]
  simp only [Function.comp_apply,millsV]
  ring

theorem wr9_eq_1 (x : ℝ) :
    wr9a1 x * deriv wr9F1 x = wr9b1 x * wr9F1 x + wr9c1 x * wr9F2 x := by
  rw [wr9a1,(wr9_has_1 x).deriv,mul_assoc,mul_div_cancel₀ _ (millsL_pos x).ne']
  exact wr9_algebra_1 (millsL x ^ 2) (millsV x)


theorem wr9_has_2 (x : ℝ) :
    HasDerivAt wr9F2 (((1-millsV x)*((millsL x)^2-millsV x)*
      (wr9 (millsV x) (wr9Der wr9P20)*(millsL x ^ 2)^0 + wr9 (millsV x) (wr9Der wr9P21)*(millsL x ^ 2)^1)
        + 2*(millsL x)^2*millsV x*(1*wr9 (millsV x) wr9P21*(millsL x ^ 2)^0))/millsL x) x := by
  have hd := ((((wr9_diff (millsV x) wr9P20).comp x (millsV_deriv x)).mul (((millsL_deriv x).pow 2).pow 0)).add
    (((wr9_diff (millsV x) wr9P21).comp x (millsV_deriv x)).mul (((millsL_deriv x).pow 2).pow 1)))
  convert hd using 1
  rw [div_eq_iff (millsL_pos x).ne']
  unfold millsQ
  simp only [pow_zero,pow_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_mul,mul_zero,zero_add]
  simp only [Function.comp_apply,millsV]
  ring

theorem wr9_eq_2 (x : ℝ) :
    wr9a2 x * deriv wr9F2 x = wr9b2 x * wr9F2 x + wr9c2 x * wr9F3 x := by
  rw [wr9a2,(wr9_has_2 x).deriv,mul_assoc,mul_div_cancel₀ _ (millsL_pos x).ne']
  exact wr9_algebra_2 (millsL x ^ 2) (millsV x)
end Selection
