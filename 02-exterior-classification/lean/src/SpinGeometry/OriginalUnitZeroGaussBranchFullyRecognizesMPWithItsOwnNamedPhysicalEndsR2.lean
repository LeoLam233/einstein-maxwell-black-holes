import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_DOC_STATIONARY_ORBIT_IS_PRECONNECTED_AND_THE_GENUINE_SIGNED_SECOND_PROJECTIVE_POTENTIAL_ESCAPES_ON_EVERY_ORIGINAL_SECTION_WITHOUT_AN_INDEPENDENT_MARKED_END_RAW_M117
import C30RSeatSpin.OriginalStaticNamedEndsReadEveryCountedPhysicalLimitOnTheSameQuotientR2
import TOD2_C30R_ACTUAL_THE_ZERO_PRICE_STATIC_BRANCH_GIVES_ONE_NATIVE_DEVELOPMENT_AND_READS_ITS_ORIGINAL_END_LIMITS_WITHOUT_ANY_GIVEN_NEW_CYLINDER_HEIGHT_JETS_M465
import TOD2_C30R_ACTUAL_THE_STATIC_DOUBLE_ZERO_BRANCH_EXCLUDES_EVERY_GENUINE_ORIGINAL_DOUBLE_HORIZON_LABEL_DIRECTLY_FROM_ITS_OLD_KOMAR_AND_MAXWELL_M469
import TOD2_C30R_ACTUAL_THE_TRUE_CLOSED_CORE_OF_THE_OPEN_ORIGINAL_ENDS_GIVES_THE_OLD_MAXIMAL_GRAPH_ITS_OWN_UNIT_NORMAL_MASS_AND_BOTH_SIGNED_CHARGES_M423

/-!
For the original zero-cost unit-charge branch the true old maximal graph
pays its own strict lapse, the true spacetime Komar--Maxwell rows exclude
every double-edge mark, and the genuine counted original ends supply the
named optical limits. The resulting physical MP recognition no longer
accepts a callback postulating those limits or an independent inner end
marking. The actual geometric and Dirac inputs remain unchanged.
-/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Topology Tod4 RestHarmonic SpinClifford PairedGeometry ChartCovariance
open EMClassification.C30RSeatEnds SpinObstruction SpinEnd SwitchedFlux EMClassification.PairedFlux
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [TopologicalSpace S] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem kn_actual_unit_charge_zero_Gauss_branch_recognizes_the_same_original_MP_spacetime_from_genuinely_counted_ends_without_input_of_named_optical_limits
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    {k:ℕ} {u₀:OrbitSpace H.flow H.outside→ℝ}
    {e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K:RestMassActualOneGraphNativeADMBook H τ D u₀ e) (tag:K.hasNativeWindows)
    (cut:∀y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (ends:RestMassActualFinitePhysicalGraphEndsWithClosedCore K (Fin k))
    (R:OriginalC30RSignedDegreeSection H)
    (onto:Surjective (fun p:R.sectionSet=>H.actualOrbitProjection p.val))
    (copies:∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (v:∀i,↥(Ioo (0:ℝ) (copies i).a)) (use:∀i,(v i).val<(copies i).use)
    (core:Set (OrbitSpace H.flow H.outside)) (ck:IsCompact core)
    (count:
      let remote:=(Subtype.val:H.outside→M) ⁻¹' endTail H.selectedEnd.ι R.R
      ∀q,q∉core→q∉H.actualOrbitProjection '' remote→
        Subsingleton ((i:edgeComponents R.sectionSet) × actualSourceBranchFibre (copies i) (v i).val q))
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (o:OrbitSpace H.flow H.outside)
    (signed:C.chart o=e ∨ C.chart o=knActualReflectedPhysicalOrbitChart e)
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (R₀:ℝ) (later:max K.late.R D.productRadius<R₀) (Rpos:0≤R₀)
    (r₀:ℝ) (target:e.target={y|r₀<‖y‖})
    (I:Fin k→OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×ActualEndUnitSphere))
    (start lo:Fin k→ℝ) (st:∀i,lo i<start i)
    (It:∀i,(I i).target=Ioi (lo i) ×ˢ (univ:Set ActualEndUnitSphere))
    (sameLabel:∀i,(I i).source⊆(ends.P i).U)
    (Iclosed:∀i,IsClosed {q|q∈(I i).source ∧ start i≤(I i q).1})
    (realLabel:∀i,∃n:ℕ,∀q∈knActualTrueOpenPhysicalInnerTail (ends.P i) n,
      q∈(I i).source ∧ start i≤(I i q).1)
    (θ:ℝ) (pLip:NNReal) (lip₀:pLip<1)
    (lip:LipschitzWith pLip (normOriginalRestHarmonicSpatialDisplacement D.u)) :
    let Q:=OrbitSpace H.flow H.outside
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:MeasurableSpace Q:=borel Q
    letI:BorelSpace Q:=⟨rfl⟩
    let s:=max D.cutRadius 0+1
    let obs:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (obs.twoForm true) τ obs.orientation s
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (obs.twoForm false) τ obs.orientation s
    let charge:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    let p:=fun q=> -(knActualDiracSecondPotentialOnTheGenuineSection H D σ q).re
    ∀ {t Rg:Q→ℝ} {E₀ Z:RestActualSpatialDivergenceField C}
      (G:ActualUnreflectedPhysicalPairedGeometry t Rg E₀ Z) (KG:Q→M3),
    let N:=fun q=>(G.S q).n
    let ht:=fun q=>Real.log (p q+N q)
    ContMDiff CutModel RModel ∞ u₀ →
    (∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q
      (G.S q) (KG q) (G.fE q) (G.X q) (G.db q) (G.b q)) →
    (∀q,(G.S q).p=p q) → (∀q,defectQuadratic (G.S q)=0) →
    (∀q,p q^2-(N q)^2=0 ∧ 0<p q ∧ 0<N q) → Complex.normSq charge=1 →
    Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase charge →
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (∀q y,C.metric q y=knActualOriginalSectionIntrinsicMetric C (fun q=>(σ q).val)
      (knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ) q y) →
    restActualSpatialWrittenSmooth C N →
    (∀q y,y∈(C.chart q).target→HasFDerivAt (ht∘(C.chart q).symm)
      ((N ((C.chart q).symm y))⁻¹ • fderiv ℝ (p∘(C.chart q).symm) y) y ∧
      actualRecoveryDensityLaplace (C.metric q) (ht∘(C.chart q).symm) y=0) →
    (∀a b x,x∈(C.chart a).source∩(C.chart b).source→ContDiffAt ℝ ∞ (C.transition a b) (C.chart a x)) →
    (∀q y,y∈(C.chart q).target→∀i j,C.metric q y i j=C.metric q y j i) →
    (∀q y,y∈(C.chart q).target→∀w:Tangent,w≠0→0<spinPhysicalQuadratic (C.metric q y) w) →
    (∀q,Nonempty (ActualLocalImprovedLimitAtPoint C ht q)) →
    ∃(P:MPCenters k) (J:ChartDiffeo H.outside (MPregion P)) (φ:ℝ),
      (φ=θ ∨ φ= -θ) ∧ MatchesMPInAt H P D.a⁻¹ φ J ∧ ExteriorClassificationConclusion H := by
  classical
  intro Q
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:MeasurableSpace Q:=borel Q
  letI:BorelSpace Q:=⟨rfl⟩
  intro s obs Qe Qm charge p t Rg E₀ Z G KG N ht smoothOld gRow Pexact zero rad unitCharge phase ss ch sh oldHarmonic hRead nSmooth jets changeGeom sym pos spin
  let σo:=fun q:Q=>D.product (u₀ q,q)
  obtain ⟨os,_,⟨n,normal,la,_⟩,_,μ,_,_,_,_,_,_,_,_,_⟩:=
    kn_actual_the_real_old_maximal_graph_with_its_genuine_open_inner_ends_and_closed_compact_cores_supplies_the_same_strict_old_lapse_and_physical_end_and_charge_book
      H D K tag cut ends smoothOld
  have sc:D.cutRadius<s:=(le_max_left _ _).trans_lt (lt_add_one _)
  have sp:0<s:=(le_max_right _ _).trans_lt (lt_add_one _)
  have fields(q:Q):(G.S q).E₁=0 ∧ (G.S q).B₁=0 ∧ (G.S q).magnetic=0 := by
    obtain ⟨_,el,mg,_,se⟩:=actual_zero_defect_fields (G.S q) (zero q)
    exact ⟨el,mg,se⟩
  have noDouble:∀l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside),
      l.point∈H.HplusClosed→l.point∈H.HminusClosed→False :=
    kn_actual_the_true_static_double_zero_Dirac_branch_excludes_every_genuine_old_double_horizon_label_without_extending_the_final_clock
      H D μ s sc sp σo σ os sec n normal (fun q=>(la q).2) C orient θ G KG gRow Pexact fields rad unitCharge phase ss ch sh
  obtain ⟨literal,_,_⟩:=
    kn_actual_the_radial_Dirac_scalar_of_any_true_section_of_the_original_marked_stationary_product_agrees_on_every_orbit_with_the_unbounded_same_ADM_potential H D σ sec μ
  change p=knActualPhysicalOriginalRadialPotential H D at literal
  let w:SpaceModel:=EuclideanSpace.single 0 (1:ℝ)
  letI : Nonempty ActualEndUnitSphere := ⟨⟨w,by change dist w 0=1; simp [w,dist_zero_right]⟩⟩
  letI : CompactSpace ActualEndUnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0:SpaceModel) 1)
  have chAt (q:Q):ContMDiffAt CutModel NativeSpaceModel ∞ (C.chart q) q :=
    (ch q).contMDiffAt ((C.chart q).open_source.mem_nhds (C.memSource q))
  obtain ⟨_,Y,A,P,J,φ,_e,sign,physical,_src,_tgt,_ev,_lap,_d,_clock,_flow,done⟩:=
    kn_actual_the_true_static_Dirac_branch_builds_one_physical_optical_development_then_classifies_using_only_the_actual_limits_of_that_same_development_on_named_ends
      H D μ s sc sp σo σ os sec n normal (fun q=>(la q).2) C orient θ G KG gRow Pexact zero
      (fun q=>⟨(rad q).1,(rad q).2.1⟩) unitCharge phase ss ch sh hRead nSmooth
      (fun q y hy=>(jets q y hy).1) (fun q y hy=>(jets q y hy).2) pLip lip₀ lip
      o R₀ changeGeom sym pos spin (k:=k) (Ω:=ActualEndUnitSphere) e r₀ target signed cut oldHarmonic (by
        intro Y _ Yg F
        obtain ⟨A,_mark,_At,_samePoints,pts,lapse,far⟩:=
          kn_actual_the_same_old_named_cylinders_inherit_all_physical_static_limits_from_the_counted_original_R20_section_without_an_independent_track_or_decay
            H D K tag cut ends R onto copies v use core ck count noDouble C o signed R₀ later Rpos
            I start lo st It sameLabel Iclosed realLabel σ (fun q=>Real.log (N q)) smoothOld ss chAt Y _ Yg F
        refine ⟨A,pts,?_,?_⟩
        · intro i ε E
          obtain ⟨T,ld⟩:=lapse i ε E
          exact ⟨T,fun r hr z=>by simpa only [Real.exp_log ((rad (A.cylinder i (r,z))).2.2)] using ld r hr z⟩
        · change ∀L:ℝ,∃T:ℝ,∀y:SpaceModel,T≤‖y‖→L<p ((C.chart o).symm y)
          rw [literal]
          exact far)
  exact ⟨P,J,φ,sign,physical,done⟩

end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.kn_actual_unit_charge_zero_Gauss_branch_recognizes_the_same_original_MP_spacetime_from_genuinely_counted_ends_without_input_of_named_optical_limits
