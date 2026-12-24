import TOD2_REALIZATION_MP_NATIVE_COORDINATE_LINE_JETS_R3
import TOD2_REALIZATION_MP_ACTUAL_STATIC_FOUR_CURVATURE_R4
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! First words of the exact native MP metric which
appears in the original realization, from the one
positive harmonic potential. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff
noncomputable section
set_option maxRecDepth 4820
set_option maxHeartbeats 4600000
local notation "V" => SpaceTimeModel

def mpNativeMetricDerivativeRow (H:ℝ) (u:MPIndex→ℝ) (k:Ix4) : Matrix Ix4 Ix4 ℝ :=
  Fin.cases 0 (fun a:MPIndex=>Matrix.diagonal
    (Fin.cases (2*(H^2)⁻¹*u a) (fun _ : MPIndex=>2*H^2*u a))) k

namespace MPCenters
variable {k:ℕ}

def actualMPFullNativeH (P:MPCenters k) : V→ℝ := P.actualMPAmbientH ∘ normMPNativeSpatialProjection
def actualMPFullNativeMetric (P:MPCenters k) : Cov2 := fun z=>mpStaticNativeMetric (P.actualMPFullNativeH z)

theorem actualMP_true_native_metric_first_word
    (P:MPCenters k) (z:V) (x:P.Exterior) (Z:normMPNativeSpatialProjection z=x.val)
    (s i j:Ix4) :
    chartPartial (fun y=>P.actualMPFullNativeMetric y i j) z s=
      mpNativeMetricDerivativeRow (P.actualMPFullNativeH z) (P.actualMPAmbientLogGradient x.val) s i j := by
  let H := P.actualMPFullNativeH
  let u := P.actualMPAmbientLogGradient x.val
  have H0 : 0<H z := by
    change 0<P.actualMPAmbientH (normMPNativeSpatialProjection z)
    rw [Z]
    exact P.actualMPAmbientH_pos x.val
  obtain ⟨hx,_⟩ := P.actualMP_native_exterior_smooth_field_and_axis_gradient x
  have re : DifferentiableAt ℝ H z :=
    (show DifferentiableAt ℝ P.actualMPAmbientH (normMPNativeSpatialProjection z) from
      Z.symm ▸ hx.differentiableAt (by simp)).comp z normMPNativeSpatialProjection.differentiableAt
  have fH (i:MPIndex) : P.actualMPAmbientAxisGradient x.val i=H z*u i := by
    change P.actualMPAmbientAxisGradient x.val i=
      P.actualMPAmbientH (normMPNativeSpatialProjection z)*(P.actualMPAmbientAxisGradient x.val i/P.actualMPAmbientH x.val)
    rw [Z]
    have e := P.actualMPAmbientH_pos x.val
    field_simp [e.ne']
  have Hs (s:Ix4) : fderiv ℝ H z (eAxis s)=H z*Fin.cases (0:ℝ) u s := by
    have H₁ := (P.actualMP_native_all_cartesian_scalar_and_log_words z x Z s 0).1
    change fderiv ℝ H z (eAxis s)=_ at H₁
    rw [H₁]
    refine Fin.cases ?_ (fun i=>?_) s
    · simp
    · exact fH i
  have T (s:Ix4) : chartPartial (fun y=> -(H y^2)⁻¹) z s=
      2*(H z^2)⁻¹*Fin.cases (0:ℝ) u s := by
    have y := (((hasDerivAt_inv (pow_ne_zero 2 H0.ne')).hasFDerivAt.comp z (re.hasFDerivAt.pow 2)).neg).fderiv
    have jj := congrArg (fun D:V→L[ℝ]ℝ=>D (eAxis s)) y
    change fderiv ℝ (fun w:V=> -(H w^2)⁻¹) z (eAxis s)=_ at jj
    unfold chartPartial
    rw [jj]
    simp only [_root_.neg_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
      _root_.smul_apply,smul_eq_mul,Hs]
    norm_num
    field_simp [H0.ne']
  have S (s:Ix4) : chartPartial (fun y=>H y^2) z s=2*H z^2*Fin.cases (0:ℝ) u s := by
    have jj := congrArg (fun D:V→L[ℝ]ℝ=>D (eAxis s)) (re.hasFDerivAt.pow 2).fderiv
    unfold chartPartial
    rw [jj]
    simp only [_root_.smul_apply,smul_eq_mul,Hs]
    ring
  by_cases L:i=j
  · subst j
    simp only [actualMPFullNativeMetric,mpStaticNativeMetric,Matrix.diagonal_apply,ite_true]
    refine Fin.cases ?_ (fun i=>?_) i
    · have F : chartPartial (fun y=> -(H y^2)⁻¹) z s=
          mpNativeMetricDerivativeRow (H z) u s 0 0 := by
        rw [T]
        refine Fin.cases ?_ (fun a=>?_) s <;> simp [mpNativeMetricDerivativeRow]
      exact F
    · have F : chartPartial (fun y=>H y^2) z s=
          mpNativeMetricDerivativeRow (H z) u s i.succ i.succ := by
        rw [S]
        refine Fin.cases ?_ (fun a=>?_) s <;> simp [mpNativeMetricDerivativeRow]
      exact F
  · simp only [actualMPFullNativeMetric,mpStaticNativeMetric,Matrix.diagonal_apply,L,ite_false]
    have T : chartPartial (fun _ : V=>(0:ℝ)) z s=0 := by
      unfold chartPartial
      exact congrArg (fun P:V→L[ℝ]ℝ=>P (eAxis s)) (hasFDerivAt_const (0:ℝ) z).fderiv
    rw [T]
    refine Fin.cases ?_ (fun a=>?_) s <;> simp [mpNativeMetricDerivativeRow,L]

end MPCenters
end
end EMClassification
#print axioms EMClassification.MPCenters.actualMP_true_native_metric_first_word
