import TOD2_REALIZATION_MP_SIGNED_REGULAR_FACTOR_R2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! True ingoing and outgoing times for one actual MP root.
Their bounded-time windows are separated on the physical
exterior overlap as r tends to zero. -/
namespace EMClassification
open Set Filter Function
open scoped BigOperators Topology
noncomputable section
set_option maxRecDepth 4380
set_option maxHeartbeats 2600000

def mpActualSignedShiftPrimitive (m h₀ r : ℝ) : ℝ :=
  -(m^2/r)+2*m*h₀*Real.log r+h₀^2*r

theorem norm_MP_actual_shift_primitive_derivative
    (m h₀ r : ℝ) (r0 : 0<r) :
    HasDerivAt (mpActualSignedShiftPrimitive m h₀) ((m/r+h₀)^2) r := by
  have L := ((hasDerivAt_const r (m^2)).div (hasDerivAt_id' r) r0.ne').neg
  have G := (Real.hasDerivAt_log r0.ne').const_mul (2*m*h₀)
  have T := (hasDerivAt_id' r).const_mul (h₀^2)
  have H := (L.add G).add T
  apply H.congr_deriv
  simp only [zero_mul,zero_sub,mul_one,div_eq_mul_inv]
  ring

theorem norm_MP_actual_opposite_shift_separates_bounded_windows
    (m h₀ A B : ℝ) (m0:0<m) (h0:0≤h₀) (A0:0≤A) (B0:0≤B) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ τ : ℝ,
      |τ+mpActualSignedShiftPrimitive m h₀ r|≤A→
      |τ-mpActualSignedShiftPrimitive m h₀ r|≤B→False := by
  let K := A+B+h₀^2+1
  have K0 : 0<K := by unfold K;positivity
  let δ := min 1 (m^2/K)
  have d0 : 0<δ := lt_min_iff.mpr ⟨zero_lt_one,div_pos (sq_pos_of_pos m0) K0⟩
  refine ⟨δ,d0,?_⟩
  intro r r0 rd τ E F
  have r1 : r<1 := rd.trans_le (min_le_left _ _)
  have rb : r<m^2/K := rd.trans_le (min_le_right _ _)
  have Km : K<m^2/r := by
    have E := (lt_div_iff₀ K0).mp rb
    exact (lt_div_iff₀ r0).mpr (by simpa only [mul_comm] using E)
  have lg : Real.log r≤0 := Real.log_nonpos r0.le r1.le
  have lg' : 2*m*h₀*Real.log r≤0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) lg
  have lr : h₀^2*r≤h₀^2 := by nth_rewrite 2 [←mul_one (h₀^2)];exact mul_le_mul_of_nonneg_left r1.le (sq_nonneg _)
  have No : 2*mpActualSignedShiftPrimitive m h₀ r< -(A+B) := by
    unfold mpActualSignedShiftPrimitive
    dsimp only [K] at Km
    linarith only [Km,lg',lr,A0,B0]
  have e := (abs_le.mp E).1
  have f := (abs_le.mp F).2
  linarith only [e,f,No]

namespace MPCenters
variable {k : ℕ}

theorem actualMPRegularBase_positive (P : MPCenters k) (i : Fin k) :
    0<P.actualMPRegularBase i := by
  unfold actualMPRegularBase
  have h : 0≤∑j:Fin k,if j=i then 0 else P.mass j/P.actualMPRegularBaseRadius i j := by
    apply Finset.sum_nonneg
    intro j _
    split
    · rfl
    · exact div_nonneg (P.mass_pos j).le (Real.sqrt_nonneg _)
  linarith only [h]

theorem actualMP_signed_chart_opposite_windows_separated
    (P : MPCenters k) (i : Fin k) (A B : ℝ) (A0:0≤A) (B0:0≤B) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ τ : ℝ,
      |τ+mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i) r|≤A→
      |τ-mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i) r|≤B→False :=
  norm_MP_actual_opposite_shift_separates_bounded_windows (P.mass i) (P.actualMPRegularBase i) A B
    (P.mass_pos i) (P.actualMPRegularBase_positive i).le A0 B0

end MPCenters
end
end EMClassification
#print axioms EMClassification.norm_MP_actual_shift_primitive_derivative
#print axioms EMClassification.MPCenters.actualMP_signed_chart_opposite_windows_separated
