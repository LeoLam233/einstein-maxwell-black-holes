import integration_tod3.RecoveryActualGlobalSectionProductReadsNativeClockOrbitAndLapseAtEveryPoint
import integration_tod3.RecoveryActualOriginalStaticGeometryFixesTailBeforeSelectingSpinDevelopment

/-! Differentiate the entire four-dimensional chart at each actual DOC
point using only the physical section clock and the native orbit
projection. The very same Gram identity of its Euclidean development
then computes all pairings on the original tangent space. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry MPCenters
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_original_native_orbit_and_registered_development_tangent_pair
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q)
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (u:OrbitSpace H.flow H.outside→ℝ)
    {V:Set SpaceTimeModel} (C:ChartDiffeo H.outside V) (e:OrbitSpace H.flow H.outside→SpaceModel)
    (clock:∀q t,C.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (e q))
    (reg:∀b y,y∈(A.chart b).target→ContDiffAt ℝ ∞ (e ∘ (A.chart b).symm) y ∧
      (actualNativeSpatialJacobian (e ∘ (A.chart b).symm) y).transpose*actualNativeSpatialJacobian (e ∘ (A.chart b).symm) y=
      Real.exp (u ((A.chart b).symm y))^2 • A.metric b y) (z:H.actualOutsideOpen) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let x:=z.val
    let q:=H.actualOrbitProjection z
    let w:=A.chart q
    let dX:TVec x→L[ℝ]SpaceModel:=mfderiv STModel NativeSpaceModel (actualRecoveryOriginalNativeOrbitRead H A q) x
    let dY:TVec x→L[ℝ]SpaceModel:=mfderiv STModel NativeSpaceModel (actualSingleCoulombSpatialProjection ∘ C.toFun) x
    ContMDiffAt CutModel NativeSpaceModel ∞ w q →
    (mfderiv STModel RModel (fun r=>C.toFun r 0) x:TVec x→L[ℝ]ℝ)=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x ∧
    ∀v a:TVec x,(∑i:Ix3,(dY v) i*(dY a) i)=
      Real.exp (u q)^2*endMatrixPair (A.metric q (w q)) (dX v) (dX a) := by
  let B:=OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel B := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ B := H.actualOrbitIsManifold
  intro x q w dX dY wc
  let Q:M→B:=actualRecoveryExtendDOC H q H.actualOrbitProjection
  have ss (z':H.actualOutsideOpen) : (D.product.symm z').2=H.actualOrbitProjection z' := by
    have h:=D.orbit (D.product.symm z').1 (D.product.symm z').2
    rw [Prod.mk.eta,D.product.apply_symm_apply] at h
    exact h.symm
  have qs:ContMDiffAt STModel CutModel ∞ Q x := by
    apply (contMDiffAt_subtype_iff (I:=STModel) (I':=CutModel) (U:=H.actualOutsideOpen) (f:=Q) (x:=z)).mp
    have qr:(fun r:H.actualOutsideOpen=>Q r.val)=(fun r=>(D.product.symm r).2) :=
      funext fun r=>(actual_recovery_extended_DOC_read_on_its_physical_source H _ _ r).trans (ss r).symm
    rw [qr];exact (contMDiff_snd.comp D.productInverseSmooth).contMDiffAt
  have q0:Q x=q:=actual_recovery_extended_DOC_read_on_its_physical_source H _ _ z
  let X:=actualRecoveryOriginalNativeOrbitRead H A q
  let Y:=actualSingleCoulombSpatialProjection ∘ C.toFun
  have hh:∀r:H.actualOutsideOpen,Q r.val=H.actualOrbitProjection r:=actual_recovery_extended_DOC_read_on_its_physical_source H _ _
  have germ:X=ᶠ[𝓝 x](w ∘ Q):=(H.actualOutside_isOpen.eventually_mem z.property).mono fun r hr=>by
    let r':H.actualOutsideOpen:=⟨r,hr⟩
    change X r=w (Q r'.val)
    rw [hh];exact actual_recovery_extended_DOC_read_on_its_physical_source H _ _ r'
  have ws:ContMDiffAt CutModel NativeSpaceModel ∞ w (Q x):=q0.symm ▸ wc
  have Xs:ContMDiffAt STModel NativeSpaceModel ∞ X x:=(ws.comp x qs).congr_of_eventuallyEq germ
  have wx:q∈w.source:=A.memSource q
  have near:∀ᶠ r in 𝓝 x,Q r∈w.source:=qs.continuousAt.eventually (w.open_source.eventually_mem (q0.symm ▸ wx))
  have cs (r:H.actualOutsideOpen) := actual_recovery_constructed_chart_reads_original_section_clock_and_orbit_everywhere H D σ sect C e clock r
  have time:(fun r=>C.toFun r 0)=ᶠ[𝓝 x]actualRecoveryOriginalSectionClock H D σ :=
    (H.actualOutside_isOpen.eventually_mem z.property).mono fun r hr=>(cs ⟨r,hr⟩).2.1
  let Z:=e ∘ w.symm
  have cy:Y=ᶠ[𝓝 x](Z ∘ X):=by
    filter_upwards [H.actualOutside_isOpen.eventually_mem z.property,germ,near] with r hr hx hin
    let r':H.actualOutsideOpen:=⟨r,hr⟩
    change actualSingleCoulombSpatialProjection (C.toFun r'.val)=e (w.symm (X r))
    rw [hx,show w.symm ((w ∘ Q) r)=Q r from w.left_inv hin,hh r',(cs r').2.2]
  have x0:X x=w q:=actual_recovery_extended_DOC_read_on_its_physical_source H _ _ z
  have rjet:=reg q (w q) (w.map_source wx)
  have zm:MDifferentiableAt NativeSpaceModel NativeSpaceModel Z (X x):=(contMDiffAt_iff_contDiffAt.mpr (x0.symm ▸ rjet.1)).mdifferentiableAt (by simp)
  have der:= (zm.hasMFDerivAt.comp x (Xs.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq cy
  have eq (v:TVec x) : dY v=fderiv ℝ Z (w q) (dX v) := by
    change mfderiv STModel NativeSpaceModel Y x v=_
    rw [der.mfderiv]
    change mfderiv NativeSpaceModel NativeSpaceModel Z (X x) (dX v)=_
    rw [mfderiv_eq_fderiv,x0]
    rfl
  refine ⟨time.mfderiv_eq,?_⟩
  intro v a
  simp only [eq]
  have G:=rjet.2
  rw [show (A.chart q).symm (w q)=q from w.left_inv wx] at G
  calc
    _=endMatrixPair (Real.exp (u q)^2 • A.metric q (w q)) (dX v) (dX a) :=
      actual_recovery_same_native_development_pairs_arbitrary_vectors Z _ _ G _ _
    _=_ := by unfold endMatrixPair;simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

#print axioms actual_recovery_original_native_orbit_and_registered_development_tangent_pair
end
end EMClassification.Tod3.Recovery