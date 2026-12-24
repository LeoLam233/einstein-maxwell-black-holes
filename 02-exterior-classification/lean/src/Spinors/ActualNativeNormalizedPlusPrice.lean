import integration_tod3.SpinActualNormalizedModifiedConnection
import integration_tod3.SpinActualFoldedDoubleConnectionPrices

/-! The native normalized connection defect does not need a
new independent integral bound. It is priced by the same
regularized Clifford book and the same amplitude gradient. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry SpinRegularization
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9500000

def actualNativeNormalizedPlusJet (h : SpatialCov2) (z : SpaceModel→Spin)
    (τ : SpaceModel→ℝ) (x : SpaceModel) (E : Tangent) (i : Ix3) : Spin :=
  let q := fun y=>normalizedSpin (actualNativeRegSpinF z τ y) (z y)
  actualNativeOrthoSpinFirst h q x i+(1/2:ℂ) • clV E (cl i (q x))

theorem actual_native_normalized_plus_defect_paid_by_same_book
    (h : SpatialCov2) (z : SpaceModel→Spin) (τ : SpaceModel→ℝ)
    (x : SpaceModel) (E : Tangent)
    (zd : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) (td : DifferentiableAt ℝ τ x)
    (tp : 0<τ x) :
    let F := actualNativeRegSpinF z τ
    let r := scalarGradError (F x) (actualNativeFrameD h F x) E
    (∑ i : Ix3,sqSpin (actualNativeNormalizedPlusJet h z τ x E i))≤
      actualNativeFrameSpinEnergyCost h z τ x+(3/2)*r := by
  intro F r
  let θ := actualNativeFrameTheta h z τ x
  let t := actualNativeFrameD h τ x
  let dz := actualNativeOrthoSpinFirst h z x
  have H := actual_normalized_parallel_residual (z x) dz θ E (τ x) tp
  dsimp only at H
  have read := actual_native_normalized_modified_spin_connection_reads_same_jet h z τ x E zd td tp
  simp only [actualNativeNormalizedPlusJet,read]
  have FG : actualNativeFrameD h F x=F x • θ:=
    (actual_native_frame_regularizer_gradient h z τ x zd td tp).2
  have er : radialGradientError (F x) θ E=(2:ℝ) • actualNativeFrameD h F x-F x • E := by
    rw [FG]
    funext i
    change 2*F x*θ i-F x*E i=2*(F x*θ i)-F x*E i
    ring
  have rh : dot (radialGradientError (F x) θ E) (radialGradientError (F x) θ E)=r := by
    rw [er]
    rfl
  change (∑ i : Ix3,sqSpin (improvedJet (F x) θ E (z x) dz i))≤
    2*(1/(F x)^2)*regularizedDefectSq θ (z x) dz+
      (3/2)*dot (radialGradientError (F x) θ E) (radialGradientError (F x) θ E) at H
  rw [rh] at H
  apply H.trans
  have d : 0≤dot (t-(3*τ x) • θ) (t-(3*τ x) • θ) :=
    norm_sq3_nonneg (t-(3*τ x) • θ)
  have a : 0≤1/(F x)^2 := div_nonneg zero_le_one (sq_nonneg _)
  have extra := mul_nonneg a (mul_nonneg (by norm_num : (0:ℝ)≤4/3) d)
  change 2*(1/(F x)^2)*regularizedDefectSq θ (z x) dz+(3/2)*r≤
    (1/(F x)^2)*(2*regularizedDefectSq θ (z x) dz+
      (4/3)*dot (t-(3*τ x) • θ) (t-(3*τ x) • θ))+(3/2)*r
  linarith only [extra]

theorem actual_native_same_folded_price_pays_normalized_plus_defect
    (h : SpatialCov2) (z : SpaceModel→Spin) (τ : SpaceModel→ℝ)
    (x : SpaceModel) (E : Tangent)
    (zd : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) (td : DifferentiableAt ℝ τ x)
    (tp : 0<τ x) (P : ℝ)
    (C : actualNativeFrameSpinEnergyCost h z τ x≤P)
    (r : scalarGradError (actualNativeRegSpinF z τ x) (actualNativeFrameD h (actualNativeRegSpinF z τ) x) E≤150*P) :
    (∑ i : Ix3,sqSpin (actualNativeNormalizedPlusJet h z τ x E i))≤226*P := by
  have H := actual_native_normalized_plus_defect_paid_by_same_book h z τ x E zd td tp
  dsimp only at H
  linarith only [H,C,r]

#print axioms actual_native_normalized_plus_defect_paid_by_same_book
#print axioms actual_native_same_folded_price_pays_normalized_plus_defect
end
end EMClassification.Tod3.SpinClifford
