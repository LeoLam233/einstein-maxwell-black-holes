import integration_tod3.RecoveryActualNativeCovectorHessianPull
import integration_tod3.RecoveryActualDevelopingDifferential
import TOD4_HORIZONTAL_ACTUAL_QUADRATIC_NORMAL_CHART_R5

/-! Every point of the original true positive spatial chart
admits its own smooth normalized nonlinear chart. The
quadratic term is chosen using the actual metric Christoffel
slots, so the first metric jet vanishes as a consequence. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry SpatialChartCovariance Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 17500000

def actualRecoveryGammaBilin (c : Ix3→SpinRealMatrix) : HorizontalSpatialConnection :=
  ∑ i : Ix3,∑ j : Ix3,(SpatialChartCovariance.axisRead i).smulRight ((SpatialChartCovariance.axisRead j).smulRight
    (WithLp.toLp 2 (fun a : Ix3=>c i a j)))

theorem actual_recovery_gamma_bilinear_coordinate_read
    (c : Ix3→SpinRealMatrix) (u v : SpaceModel) (a : Ix3) :
    actualRecoveryGammaBilin c u v a=∑ i : Ix3,∑ j : Ix3,u i*v j*c i a j := by
  change SpatialChartCovariance.axisRead a ((actualRecoveryGammaBilin c) u v)=_
  unfold actualRecoveryGammaBilin
  simp only [_root_.sum_apply,ContinuousLinearMap.smulRight_apply,_root_.smul_apply,
    smul_smul,map_sum,map_smul,smul_eq_mul]
  rfl

theorem actual_recovery_bilinear_torsion_free
    (c : Ix3→SpinRealMatrix) (S : ∀ i j a,c i a j=c j a i) (u v : SpaceModel) :
    actualRecoveryGammaBilin c u v=actualRecoveryGammaBilin c v u := by
  apply PiLp.ext
  intro a
  rw [actual_recovery_gamma_bilinear_coordinate_read,actual_recovery_gamma_bilinear_coordinate_read,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [S i j a]
  ring

theorem actual_recovery_native_normal_chart_from_original_spatial_metric
    (h : SpatialCov2) (x : SpaceModel)
    (sy : ∀ᶠ y in 𝓝 x,(h y).transpose=h y)
    (po : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (hd : ∀ a b,DifferentiableAt ℝ (fun y=>h y a b) x) :
    ∃ f : SpaceModel→SpaceModel,
      ContDiff ℝ ∞ f ∧ f 0=x ∧ IsUnit (actualChartJacobian f 0).det ∧
      actualCoordinatePull f h 0=1 ∧
      ∀ d a b,normCutSpatialPartial (fun y=>actualCoordinatePull f h y a b) 0 d=0 := by
  let B := actualSpinFrame (h x)
  have Hs (i j : Ix3) : h x i j=h x j i :=
    congrFun (congrFun sy.self_of_nhds j) i
  have dg : IsUnit (h x).det := actual_native_spin_h_det_unit (h x) Hs po
  have Bm : B.transpose*h x*B=1 := (actual_spin_dual_frame_reads_metric (h x) Hs po).2
  have Bu : IsUnit B.det := by
    have E := congrArg Matrix.det ((actual_spin_coframe_dual_exact (h x) Hs po).2)
    change (B*actualSpinCoframe (h x)).det=(1:SpinRealMatrix).det at E
    rw [Matrix.det_mul,Matrix.det_one] at E
    exact ⟨⟨B.det,(actualSpinCoframe (h x)).det,E,(mul_comm _ _).trans E⟩,rfl⟩
  let L : SpaceModel≃L[ℝ]SpaceModel :=
    (LinearEquiv.ofBijective (actualNativeCoframeVector B).toLinearMap
      (actual_native_developing_coframe_bijective B Bu)).toContinuousLinearEquiv
  let G := actualRecoveryGammaBilin (connectionSlots h x)
  have Gsy := actual_recovery_bilinear_torsion_free (connectionSlots h x)
    (actual_spatial_Christoffel_torsion_of_germ h x sy)
  let f := actualHorizontalNormalCoordinate x L G
  have f0 : f 0=x := actualHorizontal_normal_coordinate_value_zero x L G
  have fS : ContDiff ℝ ∞ f := by
    unfold f actualHorizontalNormalCoordinate
    exact (contDiff_const.add L.contDiff).sub
      (((G.contDiff.comp L.contDiff).clm_apply L.contDiff).const_smul _)
  let J := actualChartJacobian f
  have read (y : SpaceModel) (a j : Ix3) : J y a j=(fderiv ℝ f y (endUnitAxis j)) a :=
    actual_axis_jacobian f y (fS.differentiable (by simp) y) a j
  have Lr (a j : Ix3) : L (endUnitAxis j) a=B a j := by
    change actualNativeCoframeVector B (endUnitAxis j) a=B a j
    rw [actual_native_coframe_vector_component,actual_native_spatial_row_axis]
  have J0 : J 0=B := by
    ext a j
    rw [read,actualHorizontal_normal_coordinate_first x L G Gsy]
    rw [map_zero,G.map_zero,zero_apply,sub_zero,Lr]
  have Junit : IsUnit (J 0).det := by rw [J0]; exact Bu
  let q := actualCoordinatePull f h
  have q0 : q 0=1 := by
    change (J 0).transpose*h (f 0)*J 0=1
    rw [J0,f0,Bm]
  have sy0 : ∀ᶠ y in 𝓝 (f 0),(h y).transpose=h y := by rw [f0]; exact sy
  have qsy : ∀ᶠ y in 𝓝 (0:SpaceModel),(q y).transpose=q y := by
    filter_upwards [(fS.continuous.continuousAt.eventually sy0)] with y hy
    change ((J y).transpose*h (f y)*J y).transpose=(J y).transpose*h (f y)*J y
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hy,mul_assoc]
  have U (i : Ix3) :
      matrixChartPartial J 0 i= -(oldConnectionInNewDirections f h 0 i*J 0) := by
    ext a j
    have F := (SpatialChartCovariance.axisRead a).hasFDerivAt.comp (0:SpaceModel)
      (actualHorizontal_normal_coordinate_second x L G Gsy (endUnitAxis j))
    have ff := F.fderiv
    change fderiv ℝ (fun y=>SpatialChartCovariance.axisRead a (fderiv ℝ f y (endUnitAxis j))) 0=_ at ff
    have eq : (fun y=>J y a j)=(fun y=>SpatialChartCovariance.axisRead a (fderiv ℝ f y (endUnitAxis j))) :=
      funext fun y=>read y a j
    change normCutSpatialPartial (fun y=>J y a j) 0 i=_
    unfold normCutSpatialPartial
    rw [eq,ff]
    change -(G (L (endUnitAxis i)) (L (endUnitAxis j)) a)=
      -(oldConnectionInNewDirections f h 0 i*J 0) a j
    rw [actual_recovery_gamma_bilinear_coordinate_read]
    simp_rw [Lr]
    unfold oldConnectionInNewDirections
    change -(∑ b : Ix3,∑ k : Ix3,B b i*B k j*connectionSlots h x b a k)=
      -((∑ b : Ix3,J 0 b i • connectionSlots h (f 0) b)*J 0) a j
    rw [J0,f0]
    simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have z (i : Ix3) : connectionSlots q 0 i=0 := by
    change connectionSlots (actualCoordinatePull f h) 0 i=0
    rw [actual_coordinate_Christoffel_gauge h f 0 ((fS.contDiffAt).of_le (by simp))
      Junit sy0 (by rw [f0]; exact dg) (by rw [f0]; exact hd) i]
    change gaugeΓ (J 0) (J 0)⁻¹ (oldConnectionInNewDirections f h 0 i) (matrixChartPartial J 0 i)=0
    rw [U]
    unfold gaugeΓ
    rw [Matrix.mul_neg,mul_assoc,add_neg_cancel]
  refine ⟨f,fS,f0,Junit,q0,?_⟩
  intro d a b
  have E := actual_connectionSlots_compatible q 0 (by rw [q0]; simp) qsy d
  rw [z,Matrix.transpose_zero,zero_mul,mul_zero,add_zero] at E
  exact congrFun (congrFun E a) b

#print axioms actual_recovery_gamma_bilinear_coordinate_read
#print axioms actual_recovery_bilinear_torsion_free
#print axioms actual_recovery_native_normal_chart_from_original_spatial_metric
end
end EMClassification.Tod3.Recovery