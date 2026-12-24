import integration_tod3.RecoveryActualTheTrueOriginalStaticSectionFollowsFromItsSingleNativeMeasuredDiracBookAndPositiveScalarBranch
import integration_tod3.RecoveryActualAllOriginalPositiveStaticCasesFromOneGenuineMarkedEndAndOneNativeForwardSection

/-! The same measured spin cost, registered scalar branch and original
geometry now imply the actual metric/Maxwell identification, all
labelled inner ends and the published exterior classification.
Native smoothness is needed only at the center of each original
atlas chart; its full source/target smoothness follows by transition. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Function Topology SpinClifford PairedGeometry Tod4 RestHarmonic MPCenters
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

theorem actual_recovery_the_original_native_spatial_charts_are_smooth_on_their_entire_true_overlap_from_the_marked_germs
    {B:Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
    (A:ActualSpatialMetricAtlas B)
    (tr:∀p q x,x∈(A.chart p).source∩(A.chart q).source→ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x))
    (cmp:∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart q) q ∧ ContMDiffAt NativeSpaceModel CutModel ∞ (A.chart q).symm (A.chart q q))
    (p:B) :
    ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p) (A.chart p).source ∧
      ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p).symm (A.chart p).target := by
  constructor
  · intro x hx
    have s:ContMDiffAt NativeSpaceModel NativeSpaceModel ∞ (A.transition x p) (A.chart x x):=contMDiffAt_iff_contDiffAt.mpr (tr x p x ⟨A.memSource x,hx⟩)
    have e:(A.chart p)=ᶠ[𝓝 x] (A.transition x p ∘ (A.chart x)):=((A.chart x).open_source.eventually_mem (A.memSource x)).mono fun z hz=>(A.transition_reads hz).symm
    exact ((s.comp x (cmp x).1).congr_of_eventuallyEq e).contMDiffWithinAt
  · intro y hy
    let x:=(A.chart p).symm y
    have hx:x∈(A.chart p).source:=(A.chart p).map_target hy
    have atx:A.chart p x=y:=(A.chart p).right_inv hy
    have s:ContMDiffAt NativeSpaceModel NativeSpaceModel ∞ (A.transition p x) y:=atx ▸ (contMDiffAt_iff_contDiffAt.mpr (tr p x x ⟨hx,A.memSource x⟩))
    have read:A.transition p x y=A.chart x x:=rfl
    have top:ContinuousAt (A.chart p).symm y:=(A.chart p).continuousOn_symm.continuousAt ((A.chart p).open_target.mem_nhds hy)
    have near:∀ᶠ z in 𝓝 y,(A.chart p).symm z∈(A.chart x).source:=top.eventually ((A.chart x).open_source.eventually_mem (A.memSource x))
    have e:(A.chart p).symm=ᶠ[𝓝 y] ((A.chart x).symm ∘ A.transition p x):=near.mono (fun z hz=>((A.chart x).left_inv hz).symm)
    have inv:ContMDiffAt NativeSpaceModel CutModel ∞ (A.chart x).symm (A.transition p x y):=read.symm ▸ (cmp x).2
    exact ((inv.comp y s).congr_of_eventuallyEq e).contMDiffWithinAt

variable {M S Ω:Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_the_whole_original_positive_static_classification_with_every_inner_end_from_the_one_measured_physical_spin_book
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (p:NNReal) (p1:p<1) (lip:LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement D.u)) {k:ℕ}
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (u:OrbitSpace H.flow H.outside→ℝ)
    (o:OrbitSpace H.flow H.outside) (R:ℝ) (outer:∀z:SpaceModel,R<‖z‖→z∈(A.chart o).target)
    (us:∀b,ContDiffOn ℝ ∞ (u ∘ (A.chart b).symm) (A.chart b).target)
    (tr:∀b c x,x∈(A.chart b).source∩(A.chart c).source→ContDiffAt ℝ ∞ (A.transition b c) (A.chart b x))
    (sy:∀b x,x∈(A.chart b).target→∀i j,A.metric b x i j=A.metric b x j i)
    (po:∀b x,x∈(A.chart b).target→∀w:Tangent,w≠0→0<spinPhysicalQuadratic (A.metric b x) w)
    (pu:∀b z,z∈(A.chart b).target→actualRecoveryDensityLaplace (A.metric b) (u ∘ (A.chart b).symm) z=0)
    (improved:∀q,Nonempty (ActualLocalImprovedLimitAtPoint A u q))
    (ends:ActualRecoveryOriginalCylinderEnds A (fun q=>Real.exp (u q)) (A.chart o).symm R k Ω)
    (marked:∀z∈(A.chart o).target,(D.product (0,(A.chart o).symm z)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ z))
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q)
    (θ:ℝ) (measured:∀z,ActualRecoveryMeasuredOriginalPositiveStaticNode H D σ A u θ z) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    (∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart q) q ∧ ContMDiffAt NativeSpaceModel CutModel ∞ (A.chart q).symm (A.chart q q)) →
    ContMDiff CutModel STModel ∞ σ →
    ∃(P:MPCenters k) (C:ChartDiffeo H.outside (MPregion P)) (φ:ℝ)
      (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel),
      (φ=θ ∨ φ= -θ) ∧ MatchesMPInAt H P D.a⁻¹ φ C ∧
      e.source=univ ∧ e.target=(range P.mpActualEuclideanCenter)ᶜ ∧
      (∀q,P.mpActualSameEuclideanHarmonicDeviation (e q)=(Real.exp (u q))⁻¹) ∧
      (∀i V,V∈𝓝 (P.mpActualEuclideanCenter i)→∃B,∀s≥B,∀z,e (ends.cylinder i (s,z))∈V) ∧
      (∀q t,C.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (e q)) ∧
      ExteriorClassificationConclusion H := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro cmp σs
  have sections (z:H.actualOutsideOpen):actualRecoveryOriginalForwardStaticSliceSlots H D σ A u θ z:=by
    let q:=H.actualOrbitProjection z
    obtain ⟨es,ei⟩:=actual_recovery_the_original_native_spatial_charts_are_smooth_on_their_entire_true_overlap_from_the_marked_germs A tr cmp q
    exact actual_recovery_the_one_original_physical_book_forces_every_native_positive_static_metric_and_field_slot H D σ A u θ z σs es ei (us q) (measured z)
  exact actual_recovery_complete_classification_from_the_same_real_forward_slices_and_original_harmonic_marking H τ D p p1 lip A u o R outer us tr sy po pu improved ends marked σ sect θ sections cmp σs

#print axioms actual_recovery_the_original_native_spatial_charts_are_smooth_on_their_entire_true_overlap_from_the_marked_germs
#print axioms actual_recovery_the_whole_original_positive_static_classification_with_every_inner_end_from_the_one_measured_physical_spin_book
end
end EMClassification.Tod3.Recovery
