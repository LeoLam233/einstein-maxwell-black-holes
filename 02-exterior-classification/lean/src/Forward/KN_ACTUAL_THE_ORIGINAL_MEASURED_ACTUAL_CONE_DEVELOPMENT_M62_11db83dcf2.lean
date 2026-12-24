import integration_tod3.RecoveryActualRotationNormLocallyConstant
import integration_tod3.RecoveryActualRoundAxialKilling
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry SpatialChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000

theorem kn_actual_a_genuine_developing_room_and_the_true_original_raised_shift_one_form_give_all_Euclidean_Killing_components_without_a_separate_Lie_derivative
    (U V:Set SpaceModel) (uo:IsOpen U) (vo:IsOpen V) (g:SpatialCov2) (ξ:SpaceModel→Tangent)
    (f Z:SpaceModel→SpaceModel) (fv:MapsTo f V U) (fs:ContDiffOn ℝ ∞ f V)
    (gs:∀i j,ContDiffOn ℝ ∞ (fun x=>g x i j) U) (sym:∀x∈U,(g x).transpose=g x)
    (ps:∀i,ContDiffOn ℝ ∞ (fun x=>ξ x i) U)
    (kill:∀x∈U,actualRecoveryCovectorJet g ξ x+(actualRecoveryCovectorJet g ξ x).transpose=0)
    (sameMetric:∀y∈V,actualCoordinatePull f g y=1)
    (native:∀y∈V,(Z y).ofLp=actualRecoveryCovectorPull f ξ y):
    ContDiffOn ℝ ∞ Z V ∧ ∀y∈V,∀i j:Ix3,actualRecoveryFlatKillingSlot Z y i j+actualRecoveryFlatKillingSlot Z y j i=0:=by
  let q:=actualCoordinatePull f g
  let r:=actualRecoveryCovectorPull f ξ
  let T:=actualNativeDevelopingVector (fun i y=>r y i)
  have rs (i:Ix3):ContDiffOn ℝ ∞ (fun y=>r y i) V:=by
    change ContDiffOn ℝ ∞ (fun y=>∑k:Ix3,actualChartJacobian f y k i*ξ (f y) k) V
    exact ContDiffOn.sum (fun k _=>(actual_chartJacobian_smoothOn f V vo fs k i).mul ((ps k).comp fs fv))
  have ts:ContDiffOn ℝ ∞ T V:=ContDiffOn.sum (fun a _=>(rs a).smul_const (endUnitAxis a))
  have eq:EqOn Z T V:=by
    intro y hy
    ext i
    exact (congrFun (native y hy) i).trans (actual_native_developing_vector_component (fun k x=>r x k) y i).symm
  have zs:ContDiffOn ℝ ∞ Z V:=ts.congr eq
  refine ⟨zs,?_⟩
  intro y hy i j
  let J:=actualChartJacobian f y
  have eqM:=congrArg Matrix.det (sameMetric y hy)
  change (J.transpose*g (f y)*J).det=(1:SpinRealMatrix).det at eqM
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at eqM
  have uj:IsUnit J.det:=isUnit_iff_ne_zero.mpr (fun d=>by rw [d,zero_mul,mul_zero] at eqM;exact zero_ne_one eqM)
  have ug:IsUnit (g (f y)).det:=isUnit_iff_ne_zero.mpr (fun d=>by rw [d,mul_zero,zero_mul] at eqM;exact zero_ne_one eqM)
  let N:=actualRecoveryCovectorJet g ξ (f y)
  have v:actualRecoveryCovectorJet q r y=J.transpose*N*J:=
    actual_recovery_covariant_real_one_form_jet_pulls g f ξ y ((fs.contDiffAt (vo.mem_nhds hy)).of_le (by simp))
      uj ((uo.eventually_mem (fv hy)).mono (fun x hx=>sym x hx)) ug
      (fun a b=>((gs a b).contDiffAt (uo.mem_nhds (fv hy))).differentiableAt (by simp))
      (fun a=>((ps a).contDiffAt (uo.mem_nhds (fv hy))).differentiableAt (by simp))
  have zero:actualRecoveryCovectorJet q r y+(actualRecoveryCovectorJet q r y).transpose=0:=by
    rw [v]
    calc
      _=J.transpose*(N+N.transpose)*J:=by simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_add,Matrix.add_mul,mul_assoc]
      _=0:=by rw [kill _ (fv hy),mul_zero,zero_mul]
  have ga (a:Ix3):actualNativeSpinGamma q a y=0:=by
    have germ:q=ᶠ[𝓝 y](fun _=>1):=(vo.eventually_mem hy).mono (fun x hx=>sameMetric x hx)
    rw [actual_native_spin_Gamma_metric_germ germ a]
    exact actual_native_h_connection_at_normal_jet_zero (fun _=>1) y (fun k b c=>by simp [normCutSpatialPartial]) a
  have z:=congrFun (congrFun zero i) j
  change actualNativeCovectorDerivative q r y i j+actualNativeCovectorDerivative q r y j i=0 at z
  simp only [actualNativeCovectorDerivative,ga,Matrix.zero_apply,zero_mul,Finset.sum_const_zero,sub_zero] at z
  have conv (a b:Ix3):actualRecoveryFlatKillingSlot Z y a b=normCutSpatialPartial (fun w=>r w b) y a:=by
    have diff:DifferentiableAt ℝ Z y:=(zs.contDiffAt (vo.mem_nhds hy)).differentiableAt (by simp)
    have e2:(fun w=>Z w b)=ᶠ[𝓝 y](fun w=>r w b):=(vo.eventually_mem hy).mono (fun w hw=>congrFun (native w hw) b)
    have D:=((SpatialChartCovariance.axisRead b).hasFDerivAt.comp y diff.hasFDerivAt).fderiv
    change fderiv ℝ (fun w=>Z w b) y=(SpatialChartCovariance.axisRead b).comp (fderiv ℝ Z y) at D
    rw [e2.fderiv_eq] at D
    exact (congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis a)) D).symm
  rw [conv,conv]
  exact z

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_genuine_developing_room_and_the_true_original_raised_shift_one_form_give_all_Euclidean_Killing_components_without_a_separate_Lie_derivative
