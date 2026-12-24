import integration_tod3.RecoveryActualOuterDevelopmentReceipt
import integration_tod3.SpinActualSpatialCoordinateConnection
import integration_tod3.SpinActualNativeNormalCurvatureSymmetry

/-! The developing map need not be written as one fixed parallel-spinor
coframe on the whole exterior. Its physical Gram germ alone gives the
correct Christoffel Hessian and the quantitative C30R operator norm. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000

theorem actual_recovery_unmarked_development_native_connection
    (h : SpatialCov2) (Y : SpaceModel→SpaceModel) (x : SpaceModel)
    (Ds : ContDiffAt ℝ 2 Y x)
    (gram : ∀ᶠ y in 𝓝 x,(actualNativeSpatialJacobian Y y).transpose*actualNativeSpatialJacobian Y y=h y)
    (hd : IsUnit (h x).det) (i : Ix3) :
    actualNativeSpinPartialMatrix (actualNativeSpatialJacobian Y) i x=
      actualNativeSpatialJacobian Y x*actualNativeSpinGamma h i x := by
  let J := actualNativeSpatialJacobian Y
  let I : SpatialCov2 := fun _=>1
  have jdet : IsUnit (J x).det := by
    apply isUnit_iff_ne_zero.mpr
    intro e
    have d := congrArg Matrix.det gram.self_of_nhds
    change ((J x).transpose*J x).det=(h x).det at d
    rw [Matrix.det_mul,Matrix.det_transpose,e,zero_mul] at d
    exact isUnit_iff_ne_zero.mp hd d.symm
  have pull : actualNativeSpatialMetricPull I Y=ᶠ[𝓝 x] h := by
    filter_upwards [gram] with y hy
    change (actualNativeSpatialJacobian Y y).transpose*1*actualNativeSpatialJacobian Y y=h y
    rwa [mul_one]
  have Γ (z : SpaceModel) (k : Ix3) : actualNativeSpinGamma I k z=0 := by
    apply actual_native_spin_normal_Gamma_zero
    intro j a b
    simp [I,normCutSpatialPartial]
  have W := actual_native_spatial_Christoffel_chart_gauge I Y x Ds jdet (by simp [I])
    (by simp [I]) (fun _ _=>differentiableAt_const _) i
  rw [actual_native_spatial_Christoffel_germ pull i] at W
  have old : actualNativeSpatialOldConnection Y I x i=0 := by simp [actualNativeSpatialOldConnection,Γ]
  change actualNativeSpinGamma h i x=actualSpatialConnectionGauge (J x) (J x)⁻¹
    (actualNativeSpatialOldConnection Y I x i) (actualNativeSpinPartialMatrix J i x) at W
  simp only [old,actualSpatialConnectionGauge,mul_zero,zero_mul,zero_add] at W
  have C := congrArg (fun V : SpinRealMatrix=>J x*V) W
  rw [←mul_assoc,Matrix.mul_nonsing_inv _ jdet,one_mul] at C
  exact C.symm

theorem actual_recovery_unmarked_developing_Hessian_operator
    (h : SpatialCov2) (Y : SpaceModel→SpaceModel) (x : SpaceModel) (Ds : ContDiffAt ℝ 2 Y x)
    (gram : ∀ᶠ y in 𝓝 x,(actualNativeSpatialJacobian Y y).transpose*actualNativeSpatialJacobian Y y=h y)
    (hd : IsUnit (h x).det) (L K B : ℝ) (L0 : 0≤L) (K0 : 0≤K) (B0 : 0≤B)
    (diag : ∀ j,h x j j≤L^2) (inv : ∀ i j,|((h x)⁻¹) i j|≤K)
    (der : ∀ i j k,|normCutSpatialPartial (fun y=>h y i j) x k|≤B) :
    ‖fderiv ℝ (fderiv ℝ Y) x‖≤(729/2)*L*K*B := by
  let D := fderiv ℝ (fderiv ℝ Y) x
  let J := actualNativeSpatialJacobian Y
  let Q := (27/2)*L*K*B
  have q0 : 0≤Q := by unfold Q; positivity
  have entry (a j : Ix3) : |J x a j|≤L :=
    actual_native_developing_component_price (J x) (h x) gram.self_of_nhds L L0 a j (diag j)
  have cols (i j : Ix3) : ‖D (endUnitAxis i) (endUnitAxis j)‖≤3*Q := by
    apply actual_recovery_cartesian_bound_from_coordinate_slots _ Q q0
    intro a
    change |(fderiv ℝ (fderiv ℝ Y) x (endUnitAxis i) (endUnitAxis j)) a|≤Q
    rw [actual_recovery_cartesian_Hessian_slot Y x Ds a i j]
    have eq : (fun y=>fderiv ℝ Y y (endUnitAxis j) a)=(fun y=>J y a j) :=
      funext (fun y=>(actual_spatial_transfer_axis (fderiv ℝ Y y) a j).symm)
    rw [eq]
    change |actualNativeSpinPartialMatrix J i x a j|≤Q
    rw [actual_recovery_unmarked_development_native_connection h Y x Ds gram hd i,Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _k : Ix3,L*((9/2)*K*B) := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul (entry a k)
          (norm_original_true_spatial_Christoffel_price h x K B K0 B0 inv der k i j) (abs_nonneg _) L0
      _=Q := by simp only [Fin.sum_univ_three]; unfold Q; ring
  have E (i : Ix3) : ‖D (endUnitAxis i)‖≤3*(3*Q) :=
    actual_recovery_operator_bound_from_axes _ _ (by positivity) (cols i)
  have T : ‖D‖≤3*(3*(3*Q)) := actual_recovery_operator_bound_from_axes _ _ (by positivity) E
  refine T.trans_eq ?_
  unfold Q
  ring

#print axioms actual_recovery_unmarked_development_native_connection
#print axioms actual_recovery_unmarked_developing_Hessian_operator
end
end EMClassification.Tod3.Recovery
