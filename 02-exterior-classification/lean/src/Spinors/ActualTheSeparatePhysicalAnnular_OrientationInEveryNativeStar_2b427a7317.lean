import integration_tod3.SpinActualAnIndependentGenuineOrthonormalCollarFrameLiftsOnEachIntersectingNativeStar
import integration_tod3.SpinActualSpatialChartCurvature
import integration_tod3.SpinActualSphericalCollarPolarReferenceIsSmoothInBothNativeDirections

namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function Tod4 SpinClifford PairedGeometry SpatialChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {M:Type*} [TopologicalSpace M]

def actualSpinAnnularChartOverlap (e a:OpenPartialHomeomorph M SpaceModel) : TopologicalSpace.Opens SpaceModel:=
  ⟨e.target∩e.symm ⁻¹' a.source,e.symm.continuousOn.isOpen_inter_preimage e.open_target a.open_source⟩

def actualSpinAnnularForward (e a:OpenPartialHomeomorph M SpaceModel) (y:SpaceModel):SpaceModel:=a (e.symm y)

def actualSpinAnnularDerivative (e a:OpenPartialHomeomorph M SpaceModel) (v:SpaceModel):SpinRealMatrix:=
  actualSpatialTransferMatrix (fderiv ℝ (actualSpinAnnularForward e a) v)

theorem actual_spin_the_true_derivative_of_a_third_spatial_chart_composes_on_the_open_annular_overlap
    (e a b:OpenPartialHomeomorph M SpaceModel) (x:M) (he:x∈e.source) (ha:x∈a.source)
    (da:DifferentiableAt ℝ (actualSpinAnnularForward e a) (e x))
    (db:DifferentiableAt ℝ (actualSpinAnnularForward a b) (a x)) :
    actualSpinAnnularDerivative e b (e x)=actualSpinAnnularDerivative a b (a x)*actualSpinAnnularDerivative e a (e x) := by
  let V:=actualSpinAnnularChartOverlap e a
  have m:e x∈(V:Set SpaceModel):=⟨e.map_source he,by change e.symm (e x)∈a.source;rwa [e.left_inv he]⟩
  have eq:actualSpinAnnularForward a b ∘ actualSpinAnnularForward e a=ᶠ[𝓝 (e x)] actualSpinAnnularForward e b:=
    (V.isOpen.eventually_mem m).mono (fun v hv=>by change b (a.symm (a (e.symm v)))=b (e.symm v);rw [a.left_inv hv.2])
  have read:actualSpinAnnularForward e a (e x)=a x:=congrArg a (e.left_inv he)
  have D:DifferentiableAt ℝ (actualSpinAnnularForward a b) (actualSpinAnnularForward e a (e x)):=read.symm ▸ db
  have chain:=(D.hasFDerivAt.comp (e x) da.hasFDerivAt).fderiv
  unfold actualSpinAnnularDerivative
  rw [←eq.fderiv_eq,chain,read,actual_spatial_transfer_comp]

theorem actual_spin_the_two_real_annular_reading_directions_have_mutually_inverse_jacobians
    (e a:OpenPartialHomeomorph M SpaceModel) (x:M) (he:x∈e.source) (ha:x∈a.source)
    (da:DifferentiableAt ℝ (actualSpinAnnularForward e a) (e x)) (di:DifferentiableAt ℝ (actualSpinAnnularForward a e) (a x)) :
    actualSpinAnnularDerivative a e (a x)*actualSpinAnnularDerivative e a (e x)=1 ∧
    actualSpinAnnularDerivative e a (e x)*actualSpinAnnularDerivative a e (a x)=1 := by
  have one (b:OpenPartialHomeomorph M SpaceModel) (hb:x∈b.source):actualSpinAnnularDerivative b b (b x)=1:=by
    have E:actualSpinAnnularForward b b=ᶠ[𝓝 (b x)] id:=(b.open_target.eventually_mem (b.map_source hb)).mono (fun z hz=>b.right_inv hz)
    unfold actualSpinAnnularDerivative;rw [E.fderiv_eq,fderiv_id]
    ext i j
    rw [actual_spatial_transfer_axis];change (if j=i then (1:ℝ) else 0)=_
    simp [Matrix.one_apply,eq_comm]
  constructor
  · rw [←actual_spin_the_true_derivative_of_a_third_spatial_chart_composes_on_the_open_annular_overlap e a e x he ha da di,one e he]
  · rw [←actual_spin_the_true_derivative_of_a_third_spatial_chart_composes_on_the_open_annular_overlap a e a x ha he di da,one a ha]

theorem actual_spin_the_real_annular_derivative_is_smooth_on_its_entire_true_native_domain
    (e a:OpenPartialHomeomorph M SpaceModel)
    (fs:ContDiffOn ℝ ∞ (actualSpinAnnularForward e a) (actualSpinAnnularChartOverlap e a)) (i j:Ix3) :
    ContDiffOn ℝ ∞ (fun y=>actualSpinAnnularDerivative e a y i j) (actualSpinAnnularChartOverlap e a) := by
  let V:=actualSpinAnnularChartOverlap e a
  let f:=actualSpinAnnularForward e a
  apply (SpatialChartCovariance.actual_chartJacobian_smoothOn f V V.isOpen fs i j).congr
  intro y hy
  change actualSpatialTransferMatrix (fderiv ℝ f y) i j=actualChartJacobian f y i j
  rw [actual_axis_jacobian f y ((fs y hy).contDiffAt (V.isOpen.mem_nhds hy) |>.differentiableAt (by simp)),actual_spatial_transfer_axis]

def actualSpinAnnulusPhysicalFrameCovectors {A:ActualSpatialMetricAtlas M} (P:ActualC30RMarkedSpinPrelift A)
    (e:OpenPartialHomeomorph M SpaceModel) (p:M) (v:SpaceModel):SpinRealMatrix:=
  P.coframe p (actualSpinAnnularForward e (A.chart p) v) * actualSpinAnnularDerivative e (A.chart p) v

theorem actual_spin_the_independent_annular_chart_has_a_single_metric_gram_and_one_oriented_determinant_on_all_overlapping_stars
    {A:ActualSpatialMetricAtlas M} (P:ActualC30RMarkedSpinPrelift A) (e:OpenPartialHomeomorph M SpaceModel)
    (p q x:M) (he:x∈e.source) (hp:x∈(A.chart p).source) (hq:x∈(A.chart q).source)
    (da:DifferentiableAt ℝ (actualSpinAnnularForward e (A.chart p)) (e x)) :
    let J:=fun a=>actualSpinAnnulusPhysicalFrameCovectors P e a (e x)
    J q=nativeSpinQMatrix (P.lift p q x)*J p ∧
      (J q).transpose*J q=(J p).transpose*J p ∧ (J q).det=(J p).det := by
  intro J
  let Q:=P.lift p q x
  have unit:nativeSpinQNorm Q=1:=P.unit p q x hp hq
  have R: J q=nativeSpinQMatrix Q*J p:=by
    have comp:=actual_spin_the_true_derivative_of_a_third_spatial_chart_composes_on_the_open_annular_overlap e (A.chart p) (A.chart q) x he hp da
      (A.transitionDiff p q x ⟨hp,hq⟩)
    dsimp only [J,actualSpinAnnulusPhysicalFrameCovectors,actualSpinAnnularForward]
    rw [e.left_inv he,comp,←Matrix.mul_assoc]
    change (P.coframe q (A.chart q x)*actualSpatialTransferMatrix (fderiv ℝ (A.transition p q) (A.chart p x)))*_=_
    rw [P.physical p q x hp hq,Matrix.mul_assoc]
  refine ⟨R,?_,?_⟩
  · rw [R,Matrix.transpose_mul]
    calc
      _=(J p).transpose*((nativeSpinQMatrix Q).transpose*nativeSpinQMatrix Q)*J p:=by noncomm_ring
      _=(J p).transpose*J p:=by rw [actual_c30r_spin_quaternion_matrix_real_frame,unit,one_pow,one_smul,Matrix.mul_one]
  · rw [R,Matrix.det_mul,actual_c30r_spin_quaternion_matrix_det,unit,one_pow,one_mul]

#print axioms actual_spin_the_two_real_annular_reading_directions_have_mutually_inverse_jacobians
#print axioms actual_spin_the_real_annular_derivative_is_smooth_on_its_entire_true_native_domain
#print axioms actual_spin_the_independent_annular_chart_has_a_single_metric_gram_and_one_oriented_determinant_on_all_overlapping_stars
end
end EMClassification.Tod3.SpinObstruction