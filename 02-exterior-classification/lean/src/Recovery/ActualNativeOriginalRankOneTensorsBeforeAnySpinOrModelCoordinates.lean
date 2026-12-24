import integration_tod3.RecoveryActualSectionClockAndOrbitMetricJetsInEveryOriginalTangentSpace
import integration_tod3.RecoveryActualRealRankOneStaticInverseProducesBothPublishedPureTensors
import integration_tod3.RecoveryActualDyonicFieldReturnedByCanonicalPhysicalDualWithoutOrientationPremise

/-! The static rank-one equations before any spin coframe or global
model chart: only the original stationary product, its actual section,
the selected old spacetime tensors, the physical three-metric and
its real scalar occur. When a physical spin development is registered,
this supplies the full original metric and Maxwell match in that chart. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry MPCenters ConverseGlue StationaryRotation ChartCovariance
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3700000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def actualRecoveryPremodelOriginalPhysicalTensorPair
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (u:OrbitSpace H.flow H.outside→ℝ)
    (E:MetricField M) (z:H.actualOutsideOpen) : Prop :=
  let x:=z.val
  let q:=H.actualOrbitProjection z
  let N:=actualRecoveryOriginalOrbitLapse H u
  let dt:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
  let dN:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel N x
  let dX:TVec x→L[ℝ]SpaceModel:=mfderiv STModel NativeSpaceModel (actualRecoveryOriginalNativeOrbitRead H A q) x
  let B:=rankOneInv (D.a⁻¹ • H.T x) ((1-mpScale (N x)) • dt.toLinearMap)
  ∀v w:TVec x,H.g x v w=(mpScale (N x))⁻¹*
    (-(N x)^2*dt (B v)*dt (B w)+endMatrixPair (A.metric q (A.chart q q)) (dX (B v)) (dX (B w))) ∧
    E x v w=dN (B v)*dt (B w)-dN (B w)*dt (B v)

theorem actual_recovery_true_premodel_physical_rank_one_jet_survives_the_developed_MP_chart
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q)
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (u:OrbitSpace H.flow H.outside→ℝ)
    {k:ℕ} (P:MPCenters k) (C:ChartDiffeo H.outside (MPregion P)) (e:OrbitSpace H.flow H.outside→SpaceModel)
    (clock:∀q t,C.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (e q))
    (reg:∀b y,y∈(A.chart b).target→ContDiffAt ℝ ∞ (e ∘ (A.chart b).symm) y ∧
      (actualNativeSpatialJacobian (e ∘ (A.chart b).symm) y).transpose*actualNativeSpatialJacobian (e ∘ (A.chart b).symm) y=
      Real.exp (u ((A.chart b).symm y))^2 • A.metric b y) (E:MetricField M)
    (old:∀z,actualRecoveryPremodelOriginalPhysicalTensorPair H D σ A u E z) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    (∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart q) q) →
    ∀x∈H.outside,actualRecoveryOriginalStaticRankOnePair H D.a⁻¹ C (actualRecoveryOriginalOrbitLapse H u) E x := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro smooth x hx
  let z:H.actualOutsideOpen:=⟨x,hx⟩
  let q:=H.actualOrbitProjection z
  let N:=actualRecoveryOriginalOrbitLapse H u
  let dt:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
  let dc:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel (fun w=>C.toFun w 0) x
  let dN:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel N x
  let dX:TVec x→L[ℝ]SpaceModel:=mfderiv STModel NativeSpaceModel (actualRecoveryOriginalNativeOrbitRead H A q) x
  let dY:TVec x→L[ℝ]SpaceModel:=mfderiv STModel NativeSpaceModel (actualSingleCoulombSpatialProjection ∘ C.toFun) x
  let B:=(fun d:TVec x→L[ℝ]ℝ=>rankOneInv (D.a⁻¹ • H.T x) ((1-mpScale (N x)) • d.toLinearMap))
  have n:N x=Real.exp (u q):=actual_recovery_extended_DOC_read_on_its_physical_source H _ _ z
  have pn:0<N x:=n.symm ▸ Real.exp_pos _
  obtain ⟨time,spatial⟩:=actual_recovery_original_native_orbit_and_registered_development_tangent_pair H D σ sect A u C e clock reg z (smooth q)
  have dtEq:dc=dt:=time
  have space (a b:TVec x) : (N x)⁻¹^2*(∑i:Ix3,(dY a) i*(dY b) i)=endMatrixPair (A.metric q (A.chart q q)) (dX a) (dX b) := by
    have g:(∑i:Ix3,(dY a) i*(dY b) i)=Real.exp (u q)^2*endMatrixPair (A.metric q (A.chart q q)) (dX a) (dX b) := spatial a b
    rw [←n] at g
    rw [g,←mul_assoc,←mul_pow,inv_mul_cancel₀ pn.ne',one_pow,one_mul]
  intro a b
  change H.g x a b=(mpScale (N x))⁻¹*(-(N x)^2*dc (B dc a)*dc (B dc b)+(N x)⁻¹^2* (∑i:Ix3,(dY (B dc a)) i*(dY (B dc b)) i)) ∧
    E x a b=dN (B dc a)*dc (B dc b)-dN (B dc b)*dc (B dc a)
  rw [dtEq,space]
  exact old z a b

theorem actual_recovery_native_static_rank_one_equations_and_physical_rotation_give_actual_C30R_match
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q)
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (u:OrbitSpace H.flow H.outside→ℝ)
    {k:ℕ} (P:MPCenters k) (C:ChartDiffeo H.outside (MPregion P)) (e:OrbitSpace H.flow H.outside→SpaceModel)
    (norm:NormalizesAtEnd H D.a⁻¹) (line:∀x∈H.outside,∀t,C.toFun (H.flow.eval t x)=C.toFun x+(t/D.a⁻¹) • eAxis 0)
    (same:∀q,P.mpActualSameEuclideanHarmonicDeviation (e q)=(Real.exp (u q))⁻¹)
    (clock:∀q t,C.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (e q))
    (reg:∀b y,y∈(A.chart b).target→ContDiffAt ℝ ∞ (e ∘ (A.chart b).symm) y ∧
      (actualNativeSpatialJacobian (e ∘ (A.chart b).symm) y).transpose*actualNativeSpatialJacobian (e ∘ (A.chart b).symm) y=
      Real.exp (u ((A.chart b).symm y))^2 • A.metric b y) (E G:MetricField M) (dual:ActualDualOn H.outside H.g E G) (θ:ℝ)
    (rotation:∀x∈H.outside,∀v w:TVec x,H.F x v w=Real.cos θ*E x v w+Real.sin θ*G x v w)
    (old:∀z,actualRecoveryPremodelOriginalPhysicalTensorPair H D σ A u E z) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    (∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart q) q) →
    ∃φ:ℝ,(φ=θ ∨ φ= -θ) ∧ MatchesMPInAt H P D.a⁻¹ φ C := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro smooth
  let N:=actualRecoveryOriginalOrbitLapse H u
  have equal:=actual_recovery_derived_physical_lapse_reciprocal_equals_same_model_at_every_original_point H D σ sect P C e u same clock
  have g:=actual_recovery_true_premodel_physical_rank_one_jet_survives_the_developed_MP_chart H D σ sect A u P C e clock reg E old smooth
  have read:=actual_recovery_original_rank_one_pair_gives_both_published_pure_tensors H P C D.a⁻¹ norm.1 line N
    (fun x hx=>(equal x hx).1) (fun x hx=>(equal x hx).2) E g
  exact actual_recovery_original_pure_electric_metric_and_any_true_dual_restore_one_dyonic_angle H P D.a⁻¹ θ C norm line E G dual rotation read

#print axioms actual_recovery_true_premodel_physical_rank_one_jet_survives_the_developed_MP_chart
#print axioms actual_recovery_native_static_rank_one_equations_and_physical_rotation_give_actual_C30R_match
end
end EMClassification.Tod3.Recovery
