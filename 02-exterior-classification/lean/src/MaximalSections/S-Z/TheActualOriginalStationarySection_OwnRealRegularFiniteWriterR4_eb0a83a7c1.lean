import C30RTod5TheUnchangedPositivePartOfTheTrueSignedFiniteExtensionIsTheSameOriginalMetricInItsRegularPhysicalWriter

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "P3" => (ℝ×(ℝ×ℝ))
local notation "I₃" => 𝓘(ℝ,P3)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}

theorem c30rTod5_the_native_four_tensor_of_the_actual_physical_writer_pairs_every_original_tangent
    (X:E→M)(B:MetricField M)(q:E)(a b:E):
    let D:=mfderiv NativeSpaceTimeModel STModel X q
    chartB (restMassActualNativeSpacetimeTensorPull X B) q a b=B (X q) (D a) (D b):=by
  intro D
  have add(v:E):D v=∑i:Ix4,v i • D (eAxis i):=by
    conv_lhs => rw [←sum_smul_eAxis v]
    simp only [map_sum,map_smul]
  rw [chartB_eval]
  change (∑i:Ix4,∑k:Ix4,B (X q) (D (eAxis i)) (D (eAxis k))*(a i*b k))=B (X q) (D a) (D b)
  rw [add a,add b]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The genuine original section already controls the real finite
meridian tangent in its positive regular writer. Only the true local
event equality is needed: it is not necessary to assume a new
spacelike inequality in the intermediate radius and angle coordinates. -/
theorem c30rTod5_the_actual_old_finite_meridian_in_its_true_regular_writer_gets_the_same_spacelike_square_from_the_original_section
    {Z:Type*}[TopologicalSpace Z][ChartedSpace V Z][IsManifold CutModel ∞ Z]
    (X:E→M)(F:P3→E)(σ:Z→M)(q:P3→Z)(p:P3)(B:Cov2)
    (fs:DifferentiableAt ℝ F p)
    (xs:MDifferentiableAt NativeSpaceTimeModel STModel X (F p))
    (qs:MDifferentiableAt I₃ CutModel q p)
    (ss:MDifferentiableAt CutModel STModel σ (q p))
    (same:(X∘F)=ᶠ[𝓝 p](σ∘q))
    (raw:B (F p)=restMassActualNativeSpacetimeTensorPull X H.g (F p))
    (spa:∀a:TangentSpace CutModel (q p),let u:=mfderiv CutModel STModel σ (q p) a
      0≤H.g (σ (q p)) u u):
    ∀a:P3,0≤chartB B (F p) (fderiv ℝ F p a) (fderiv ℝ F p a):=by
  intro a
  have ff:HasMFDerivAt I₃ NativeSpaceTimeModel F p (fderiv ℝ F p):=fs.hasFDerivAt.hasMFDerivAt
  have equal:=((xs.hasMFDerivAt.comp p ff).congr_of_eventuallyEq same.symm).mfderiv.symm.trans
    (ss.hasMFDerivAt.comp p qs.hasMFDerivAt).mfderiv
  have eq:=congrArg (fun D:P3→L[ℝ]E=>D a) equal
  have point:X (F p)=σ (q p):=same.self_of_nhds
  let v:=fderiv ℝ F p a
  have pay:chartB B (F p) v v=chartB (restMassActualNativeSpacetimeTensorPull X H.g) (F p) v v:=by
    simp only [chartB_eval,raw]
  change 0≤chartB B (F p) v v
  rw [pay,c30rTod5_the_native_four_tensor_of_the_actual_physical_writer_pairs_every_original_tangent,point]
  change 0≤H.g (σ (q p)) (mfderiv NativeSpaceTimeModel STModel X (F p) v) _
  change mfderiv NativeSpaceTimeModel STModel X (F p) v=
    mfderiv CutModel STModel σ (q p) (mfderiv I₃ CutModel q p a) at eq
  let Hq := H.g (σ (q p))
  let u := mfderiv CutModel STModel σ (q p) (mfderiv I₃ CutModel q p a)
  have square:Hq (mfderiv NativeSpaceTimeModel STModel X (F p) v)
      (mfderiv NativeSpaceTimeModel STModel X (F p) v)=Hq u u :=
    congrArg (fun b:E=>Hq b b) eq
  change 0≤Hq (mfderiv NativeSpaceTimeModel STModel X (F p) v)
    (mfderiv NativeSpaceTimeModel STModel X (F p) v)
  rw [square]
  exact spa (mfderiv I₃ CutModel q p a)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_native_four_tensor_of_the_actual_physical_writer_pairs_every_original_tangent
#print axioms EMClassification.Tod4.c30rTod5_the_actual_old_finite_meridian_in_its_true_regular_writer_gets_the_same_spacelike_square_from_the_original_section
