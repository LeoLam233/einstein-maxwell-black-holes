import TOD2_C30R_ACTUAL_A_SINGLE_OPTICAL_DEVELOPMENT_IN_THE_ACTUAL_HODGE_POSITIVE_DIRAC_ATLAS_AND_THE_UNREFLECTED_ADM_GAUGE_CLASSIFIES_EVERY_GENUINE_STATIC_END_WITHOUT_IDENTIFYING_THE_TWO_ORIENTATIONS_M156
import TOD2_C30R_ACTUAL_THE_TRUE_STATIC_TAILS_AND_THEIR_MEASURED_SAME_DEVELOPMENT_LIMITS_GIVE_ALL_DISTINCT_PUNCTURES_WITHOUT_HIDDEN_CYLINDER_SPEED_ASSUMPTIONS_M462

/-! Recover the original exact dyonic static exterior from ONE chosen
physical development and limits on the same actual marked ends. The
finite univalence and harmonic pole representation only consume those
limits, not how they were measured. The original ADM chart, both
physical charges and the same stationary clock are kept. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Function Topology SpinClifford PairedGeometry Tod4 RestHarmonic MPCenters
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000
variable {M S Ω:Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_one_registered_physical_static_development_and_its_true_original_end_limits_recognize_the_entire_published_einstein_maxwell_exterior_without_independent_cylindrical_speed_assumptions
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (p:NNReal) (p1:p<1) (lip:LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement D.u)) {k:ℕ}
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (u:OrbitSpace H.flow H.outside→ℝ)
    (o:OrbitSpace H.flow H.outside) (R:ℝ)
    (e₀:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (r₀:ℝ)
    (tar:e₀.target={z|r₀<‖z‖}) (mark:A.chart o=e₀ ∨ A.chart o=knActualReflectedPhysicalOrbitChart e₀)
    (cut:∀y∈e₀.target,(D.product (0,e₀.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (us:∀b,ContDiffOn ℝ ∞ (u ∘ (A.chart b).symm) (A.chart b).target)
    (tr:∀b c x,x∈(A.chart b).source∩(A.chart c).source→ContDiffAt ℝ ∞ (A.transition b c) (A.chart b x))
    (sy:∀b x,x∈(A.chart b).target→∀i j,A.metric b x i j=A.metric b x j i)
    (po:∀b x,x∈(A.chart b).target→∀w:Tangent,w≠0→0<spinPhysicalQuadratic (A.metric b x) w)
    (pu:∀b z,z∈(A.chart b).target→actualRecoveryDensityLaplace (A.metric b) (u ∘ (A.chart b).symm) z=0)
    (Y:OrbitSpace H.flow H.outside→SpaceModel) (Yl:IsLocalHomeomorph Y)
    (reg:∀b x,x∈(A.chart b).target→ContDiffAt ℝ ∞ (Y∘(A.chart b).symm) x ∧
      (actualNativeSpatialJacobian (Y∘(A.chart b).symm) x).transpose*actualNativeSpatialJacobian (Y∘(A.chart b).symm) x=
        Real.exp (u ((A.chart b).symm x))^2 • A.metric b x)
    (ends:KnActualStaticEndTopologicalReceipt (A.chart o).symm R k Ω)
    (ownLimit:∀i,∃p:SpaceModel,∀W:Set SpaceModel,W∈𝓝 p→∃S,∀s≥S,∀z,Y (ends.cylinder i (s,z))∈W)
    (inner:∀i ε,0<ε→∃S,∀s≥S,∀z,Real.exp (u (ends.cylinder i (s,z)))<ε)
    (grow:∀L:ℝ,∃S,∀y,S≤‖y‖→L<Real.exp (u ((A.chart o).symm y)))
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q)
    (E G:MetricField M) (dual:ActualDualOn H.outside H.g E G) (θ:ℝ)
    (rotation:∀x∈H.outside,∀v w:TVec x,H.F x v w=Real.cos θ*E x v w+Real.sin θ*G x v w)
    (old:∀z,actualRecoveryPremodelOriginalPhysicalTensorPair H D σ A u E z) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let g₀:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    (∀b z,A.metric b z=restMassActualNativeSpatialSectionPull (κ∘(A.chart b).symm) g₀ z) →
    (∀b,ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart b) b ∧
      ContMDiffAt NativeSpaceModel CutModel ∞ (A.chart b).symm (A.chart b b)) →
    ContMDiffOn NativeSpaceModel CutModel ∞ e₀.symm e₀.target → ContMDiff CutModel STModel ∞ σ →
    ∃(P:MPCenters k) (C:ChartDiffeo H.outside (MPregion P)) (φ:ℝ)
      (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel),
      (φ=θ ∨ φ= -θ) ∧ MatchesMPInAt H P D.a⁻¹ φ C ∧ e.source=univ ∧ e.target=(range P.mpActualEuclideanCenter)ᶜ ∧
      (∀q,e q=Y q) ∧
      (∀q,P.mpActualSameEuclideanHarmonicDeviation (e q)=(Real.exp (u q))⁻¹) ∧
      (∀i V,V∈𝓝 (P.mpActualEuclideanCenter i)→∃B,∀s≥B,∀z,e (ends.cylinder i (s,z))∈V) ∧
      (∀q t,C.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (e q)) ∧
      (∀x∈H.outside,∀t,C.toFun (H.flow.eval t x)=C.toFun x+(t/D.a⁻¹) • eAxis 0) ∧ ExteriorClassificationConclusion H := by
  classical
  let B := OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel B := H.actualOrbitChartedSpace
  let _ : T2Space B := H.actualOutsideOrbitT2
  let _ : IsManifold CutModel ∞ B := H.actualOrbitIsManifold
  let _ : LocallyPathConnectedSpace B := ChartedSpace.locallyPathConnectedSpace SpaceModel B
  let _ : SimplyConnectedSpace B := rest_mass_actual_original_B_simply_connected H τ D
  intro κ g₀ hA compatibility rawSmooth sigma
  let w:=A.chart o
  let cutR:=max (max R r₀) (max D.cutRadius D.productRadius)
  have own:R≤cutR:=(le_max_left _ _).trans (le_max_left _ _)
  have raw:r₀≤cutR:=(le_max_right _ _).trans (le_max_left _ _)
  have dc:D.cutRadius≤cutR:=(le_max_left _ _).trans (le_max_right _ _)
  have dp:D.productRadius≤cutR:=(le_max_right _ _).trans (le_max_right _ _)
  have rawTail(z:SpaceModel)(hz:cutR<‖z‖):z∈e₀.target:=by rw [tar];exact raw.trans_lt hz
  have posTail(z:SpaceModel)(hz:cutR<‖z‖):z∈w.target:=by
    rcases mark with direct|reflected
    · change z∈(A.chart o).target;rw [direct];exact rawTail z hz
    · change z∈(A.chart o).target;rw [reflected]
      change z∈(univ:Set SpaceModel) ∧ knActualSpatialDomainSignFlip.symm z∈e₀.target
      refine ⟨mem_univ _,rawTail _ ?_⟩
      change cutR<‖knActualSpatialDomainHodgeSignIsometry z‖
      simpa only [LinearIsometryEquiv.norm_map] using hz
  have ks:ContMDiff CutModel STModel ∞ κ := (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp sigma
  have wc:=actual_recovery_native_pointwise_compatibility_gives_every_smooth_inverse_on_whole_orbit_chart A tr compatibility o
  have js(z:SpaceModel)(hz:cutR<‖z‖):MDifferentiableAt NativeSpaceModel STModel (κ∘w.symm) z:=
    (ks.contMDiffAt.comp z (wc.contMDiffAt (w.open_target.mem_nhds (posTail z hz)))).mdifferentiableAt (by simp)
  have cf(z:SpaceModel)(hz:cutR<‖z‖):ContDiffAt ℝ 2 (Y∘w.symm) z ∧
      (actualNativeSpatialJacobian (Y∘w.symm) z).transpose*actualNativeSpatialJacobian (Y∘w.symm) z=
        Real.exp (u (w.symm z))^2 • restMassActualNativeSpatialSectionPull (κ∘w.symm) g₀ z := by
    obtain ⟨s,g⟩:=reg o z (posTail z hz)
    refine ⟨s.of_le (by simp),?_⟩
    exact g.trans (congrArg (fun m=>Real.exp (u (w.symm z))^2 • m) (hA o z))
  have rawMetric(z:SpaceModel)(hz:cutR<‖z‖):actualRecoveryStaticGeometryOldMetricAt D.A.toPhysicalChart.metric
      (restTimeWrittenSlice τ z) (restMassActualNativeSpatialSectionPull (κ∘e₀.symm) g₀ z) (Real.exp (u (e₀.symm z))):=
    kn_actual_the_unreflected_harmonic_ADM_Schur_measurement_is_paid_by_the_same_optical_section_in_any_genuine_Dirac_atlas_using_the_derivative_of_the_actual_raw_rechart
       H D σ A u g₀ E old e₀ cutR dc dp cut rawSmooth hA compatibility sigma z (rawTail z hz) hz
  obtain ⟨Rel,O,R',L,rr₀,lp,_,_,far⟩:=
    kn_actual_one_original_ADM_end_and_at_most_its_true_spatial_Hodge_axis_relabeling_give_the_same_complete_finite_fiber_price_for_any_genuine_optical_development_without_changing_the_original_dual_or_marked_charges
      H D κ g₀ Y (fun q=>Real.exp (u q)) e₀ w mark cutR js cf rawMetric
  have rr:R≤R':=own.trans rr₀
  let rot:=Rel.trans O
  obtain ⟨center,inj,lim,F,fr⟩:=
    ends.the_actual_same_globally_developed_map_from_the_uniform_original_tail_limits_is_univalent_onto_the_complement_of_all_distinct_original_end_points
      Y Yl ownLimit rot R' L rr lp far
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
    Y Yl center inj F fr ends.cylinder ends.height ends.start ends.cont ends.ht ends.tailOpen ends.sideOpen lim w.symm rot R' L
    (fun y hy=>(far y hy).2.1) (ends.compactCore R' rr) (fun q=>Real.exp (u q)) (fun _=>Real.exp_pos _) V
    (fun q=>by rw [←ey];exact nV q) vD dL inner grow
  have pe : P.mpActualEuclideanCenter=center := funext pc
  have tar : e.target=(range P.mpActualEuclideanCenter)ᶜ := by rw [pe,et]
  obtain ⟨norm,C,_,clock,_,flow⟩:=actual_recovery_original_global_section_fixes_the_entire_MP_clock H τ D p p1 lip P e es tar σ sect ef ei sigma

  have allGram(b:B)(x:SpaceModel)(hx:x∈(A.chart b).target):ContDiffAt ℝ ∞ (e∘(A.chart b).symm) x ∧
      (actualNativeSpatialJacobian (e∘(A.chart b).symm) x).transpose*actualNativeSpatialJacobian (e∘(A.chart b).symm) x=
        Real.exp (u ((A.chart b).symm x))^2 • A.metric b x := by rw [eY];exact reg b x hx
  have same(q:B):P.mpActualSameEuclideanHarmonicDeviation (e q)=(Real.exp (u q))⁻¹:=by
    calc
      _=P.mpActualSameEuclideanHarmonicDeviation (Y q) := congrArg _ (ey q)
      _=V (Y q) := (repr q).symm
      _=V (e q) := congrArg V (ey q).symm
      _=_ := nV q
  have endlim(i:Fin k)(U:Set SpaceModel)(hU:U∈𝓝 (P.mpActualEuclideanCenter i)):∃B,∀s≥B,∀z,e (ends.cylinder i (s,z))∈U:=by
    rw [pc i] at hU
    obtain ⟨s,hs⟩:=lim i U hU
    exact ⟨s,fun t ht z=>by rw [ey];exact hs t ht z⟩
  obtain ⟨φ,phase,matchC⟩:=actual_recovery_native_static_rank_one_equations_and_physical_rotation_give_actual_C30R_match H D σ sect A u
    P C e norm flow same clock allGram E G dual θ rotation old (fun q=>(compatibility q).1)
  have hk:0<k:=by
    by_contra! zero
    have k₀:k=0:=Nat.eq_zero_of_le_zero zero
    subst k
    have atO:=same o
    change (∑i:Fin 0,P.mass i*‖e o-P.mpActualEuclideanCenter i‖⁻¹)=(Real.exp (u o))⁻¹ at atO
    have npos:0<(Real.exp (u o))⁻¹:=inv_pos.mpr (Real.exp_pos _)
    have no:(0:ℝ)=(Real.exp (u o))⁻¹:=by simpa using atO
    exact (ne_of_gt npos) no.symm
  exact ⟨P,C,φ,e,phase,matchC,es,tar,ey,same,endlim,clock,flow,
    P.mp_actual_every_genuine_nonempty_static_finite_pole_match_closes_the_original_classification H hk D.a⁻¹ φ C matchC⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_registered_physical_static_development_and_its_true_original_end_limits_recognize_the_entire_published_einstein_maxwell_exterior_without_independent_cylindrical_speed_assumptions
