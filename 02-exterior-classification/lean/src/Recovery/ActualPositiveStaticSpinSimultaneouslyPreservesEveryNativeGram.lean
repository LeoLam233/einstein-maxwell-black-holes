import integration_tod3.RecoveryActualFinitePhysicalEndsConstructAllPuncturesForTheSameAtlas
import integration_tod3.RecoveryActualOriginalStaticGeometryFixesTailBeforeSelectingSpinDevelopment
import integration_tod3.RecoveryActualSamePremodelADMSeedForUnivalentCovering
import integration_tod3.RecoveryActualSameGlobalMaximalSectionProducesTrueMPClock
import integration_tod3.RecoveryActualDevelopedReciprocalIsHarmonicInItsOwnGlobalChart

/-! A single positive-static branch over the actual orbit of H.
Inputs before the spin/development construction: the native metric,
the harmonic scalar, pointwise improved spin germs in that metric,
the true geometric end book, and one genuine global section.
No global spin frame, Y, Euclidean marking, limiting centers,
positive masses, harmonic model scalar, global clock, or 4D model
chart is an input. The final stationary electromagnetic tensor
identification is handled by the subsequent rank-one inverse. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Function Topology SpinClifford PairedGeometry Tod4 RestHarmonic MPCenters
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5100
set_option maxHeartbeats 4500000

variable {M S Ω:Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_complete_development_keeps_the_metric_jets_on_every_original_orbit_chart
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
    (static:∀z,R<‖z‖→actualRecoveryStaticGeometryOldMetricAt D.A.toPhysicalChart.metric (restTimeWrittenSlice τ z)
      (A.metric o z) (Real.exp (u ((A.chart o).symm z))))
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    (∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart q) q ∧ ContMDiffAt NativeSpaceModel CutModel ∞ (A.chart q).symm (A.chart q q)) →
    ContMDiff CutModel STModel ∞ σ →
    NormalizesAtEnd H D.a⁻¹ ∧ ∃(P:MPCenters k) (C:ChartDiffeo H.outside (MPregion P))
      (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel),
      e.source=univ ∧ e.target=(range P.mpActualEuclideanCenter)ᶜ ∧
      ContMDiffOn CutModel NativeSpaceModel ∞ e e.source ∧ ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target ∧
      (∀b x,x∈(A.chart b).target→ContDiffAt ℝ ∞ (e ∘ (A.chart b).symm) x ∧
        (actualNativeSpatialJacobian (e ∘ (A.chart b).symm) x).transpose*actualNativeSpatialJacobian (e ∘ (A.chart b).symm) x=
          Real.exp (u ((A.chart b).symm x))^2 • A.metric b x) ∧
      (∀q,P.mpActualSameEuclideanHarmonicDeviation (e q)=(Real.exp (u q))⁻¹) ∧
      (∀i V,V∈𝓝 (P.mpActualEuclideanCenter i)→∃B,∀s≥B,∀z,e (ends.cylinder i (s,z))∈V) ∧
      (∀q t,C.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (e q)) ∧
      (∀x∈H.outside,mfderiv STModel STModel C.toFun x (D.a⁻¹ • H.T x)=eAxis 0) ∧
      ∀x∈H.outside,∀t,C.toFun (H.flow.eval t x)=C.toFun x+(t/D.a⁻¹) • eAxis 0 := by
  let B := OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel B := H.actualOrbitChartedSpace
  let _ : T2Space B := H.actualOutsideOrbitT2
  let _ : IsManifold CutModel ∞ B := H.actualOrbitIsManifold
  let _ : LocallyPathConnectedSpace B := ChartedSpace.locallyPathConnectedSpace SpaceModel B
  let _ : SimplyConnectedSpace B := rest_mass_actual_original_B_simply_connected H τ D
  intro compatibility sigma
  obtain ⟨Y,Yl,reg⟩:=actual_recovery_one_original_development_from_local_improved_limits A u us tr sy po improved o
  let w:=A.chart o
  have ys : ContDiffOn ℝ 2 (Y ∘ w.symm) {z|R<‖z‖}:=fun z hz=>((reg o z (outer z hz)).1.of_le (by simp)).contDiffWithinAt
  have geo (z:SpaceModel) (hz:R<‖z‖) := actual_recovery_original_static_metric_applies_to_every_physical_coframe_development
    D.A.toPhysicalChart.metric (restTimeWrittenSlice τ z) (A.metric o z) _ (static z hz) (Y ∘ w.symm) z (reg o z (outer z hz)).2
  obtain ⟨O,R',L,rr,lp,far⟩:=actual_recovery_same_static_premodel_supplies_the_finite_fiber_seed H τ D Y w.symm R ys geo
  obtain ⟨center,inj,lim,F,fr⟩:=ends.original_metric_produces_its_complete_punctured_development (fun q=>Real.exp_pos _) Y Yl
    reg O R' L rr lp (fun z hz=>⟨(far z hz).1,(far z hz).2.1,(far z hz).2.2.1⟩)
  have unit (b:B) (x:SpaceModel) (hx:x∈(A.chart b).target) : IsUnit (actualNativeSpatialJacobian (Y ∘ (A.chart b).symm) x).det := by
    let J:=actualNativeSpatialJacobian (Y ∘ (A.chart b).symm) x
    have h:=congrArg Matrix.det (reg b x hx).2
    have h' : J.det*J.det=((Real.exp (u ((A.chart b).symm x)))^2)^3*(A.metric b x).det := by
      simpa only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_smul,Fintype.card_fin] using h
    have hp : 0<((Real.exp (u ((A.chart b).symm x)))^2)^3*(A.metric b x).det :=
      mul_pos (pow_pos (sq_pos_of_pos (Real.exp_pos _)) _) (A.metricPositive b x hx)
    exact isUnit_iff_ne_zero.mpr (fun h0=>by change J.det=0 at h0;rw [h0,zero_mul] at h';linarith only [h',hp])
  obtain ⟨e,es,et,ey,ef,ei⟩:=actual_recovery_punctured_homeomorphism_from_regular_development_is_native_diffeomorphism
    center o Y F fr (fun q=>⟨A.chart q,A.memSource q,(compatibility q).1,(compatibility q).2,
      (reg q _ ((A.chart q).map_source (A.memSource q))).1,unit q _ ((A.chart q).map_source (A.memSource q))⟩)
  let V:=fun y:SpaceModel=>Real.exp (-u (e.symm y))
  have eY : (e:B→SpaceModel)=Y := funext ey
  obtain ⟨nV,vS,_,vL⟩:=actual_recovery_same_registered_global_development_carries_reciprocal_to_harmonic A u e es us
    (fun b x hx=>by rw [eY];exact (reg b x hx).1) (fun b x hx=>by rw [eY];exact (reg b x hx).2) sy po pu
  have vD : ContDiffOn ℝ 2 V (range center)ᶜ:=et ▸ vS.of_le (by norm_num)
  have dL : ∀y∉range center,actualMPWrittenLaplacian V y=0 :=fun y hy=>vL y (et.symm ▸ hy)
  obtain ⟨P,pc,repr,_,_⟩:=actual_recovery_native_punctures_carry_the_real_lapse_and_construct_published_MP_model
    Y Yl center inj F fr ends.cylinder ends.height ends.start ends.cont ends.ht ends.tailOpen ends.sideOpen lim w.symm O R' L
    (fun y hy=>(far y hy).2.1) (ends.compactCore R' rr) (fun q=>Real.exp (u q)) (fun _=>Real.exp_pos _) V
    (fun q=>by rw [←ey];exact nV q) vD dL ends.original_lapse_vanishes_on_every_inner ends.grows
  have pe : P.mpActualEuclideanCenter=center := funext pc
  have tar : e.target=(range P.mpActualEuclideanCenter)ᶜ := by rw [pe,et]
  obtain ⟨norm,C,_,clock,gen,flow⟩:=actual_recovery_original_global_section_fixes_the_entire_MP_clock H τ D p p1 lip P e es tar σ sect ef ei sigma
  refine ⟨norm,P,C,e,es,tar,ef,ei,?_,?_,?_,clock,gen,flow⟩
  · rw [eY];exact reg
  · intro q
    calc
      _=P.mpActualSameEuclideanHarmonicDeviation (Y q) := congrArg _ (ey q)
      _=V (Y q) := (repr q).symm
      _=V (e q) := congrArg V (ey q).symm
      _=_ := nV q
  · intro i U hU
    rw [pc i] at hU
    obtain ⟨s,hs⟩:=lim i U hU
    exact ⟨s,fun t ht z=>by rw [ey];exact hs t ht z⟩

#print axioms actual_recovery_complete_development_keeps_the_metric_jets_on_every_original_orbit_chart
end
end EMClassification.Tod3.Recovery