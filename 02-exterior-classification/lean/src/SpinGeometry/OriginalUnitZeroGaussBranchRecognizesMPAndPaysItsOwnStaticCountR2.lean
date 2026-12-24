import C30RSeatSpin.OriginalStaticPureEndRosterHasActualUnitCountWithoutTheMixedCount
import C30RSeatSpin.OriginalUnitZeroGaussBranchFullyRecognizesMPWithItsOwnNamedPhysicalEndsR2

/-!
For the original zero-cost unit-charge branch the true old maximal graph
pays its own strict lapse, the true spacetime Komar--Maxwell rows exclude
every double-edge mark, and the genuine counted original ends supply the
named optical limits. The resulting physical MP recognition no longer
accepts a callback postulating those limits or an externally counted inner
roster. The same timelike Killing field pays the static-specific count
on the original acausal section. The actual geometric and Dirac inputs
remain unchanged.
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

theorem kn_actual_the_original_unit_charge_zero_Gauss_branch_pays_its_own_actual_end_count_and_recognizes_the_same_MP_spacetime_without_any_mixed_count_or_optical_limit_input
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    {k:ℕ} {u₀:OrbitSpace H.flow H.outside→ℝ}
    {e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K:RestMassActualOneGraphNativeADMBook H τ D u₀ e) (tag:K.hasNativeWindows)
    (cut:∀y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (ends:RestMassActualFinitePhysicalGraphEndsWithClosedCore K (Fin k))
    (R:OriginalC30RSignedDegreeSection H)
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
  have physicalRows:=
    kn_actual_the_original_static_double_zero_inverse_gives_the_exact_Komar_maxwell_lapse_relation_before_any_end_geometry
      H D μ s sc sp σo σ os sec n normal (fun q=>(la q).2) C orient θ G KG gRow Pexact fields rad unitCharge phase ss ch sh
  have noDouble:∀l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside),
      l.point∈H.HplusClosed→l.point∈H.HminusClosed→False :=
    fun l hp hm=>kn_actual_the_same_old_Komar_Maxwell_lapse_identity_excludes_each_true_registered_original_double_horizon_label_without_any_final_graph_trace H D θ l hp hm physicalRows
  have tl : ∀x∈R.sectionSet,H.g x.val (H.T x.val) (H.T x.val)<0 := by
    intro x _
    have positive:0< -(H.g x.val (D.a⁻¹ • H.T x.val) (D.a⁻¹ • H.T x.val)):=(physicalRows x.val x.property).1
    by_contra hn
    have base:0≤H.g x.val (H.T x.val) (H.T x.val):=le_of_not_gt hn
    have a0:0≤D.a⁻¹:=(inv_pos.mpr D.a0).le
    have scale:0≤H.g x.val (D.a⁻¹ • H.T x.val) (D.a⁻¹ • H.T x.val) := by
      simpa [map_smul,smul_eq_mul,mul_assoc] using mul_nonneg a0 (mul_nonneg a0 base)
    exact (not_lt_of_ge (neg_nonpos.mpr scale)) positive
  obtain ⟨onto,copies,v,use,count⟩:=
    the_actual_static_original_section_without_any_double_marks_produces_its_entire_material_roster_and_global_unit_count_without_the_mixed_counting_theorem R noDouble tl
  exact kn_actual_unit_charge_zero_Gauss_branch_recognizes_the_same_original_MP_spacetime_from_genuinely_counted_ends_without_input_of_named_optical_limits
    H D K tag cut ends R onto copies v use (∅:Set Q) isCompact_empty (fun q _ _=>count q)
    σ sec C o signed orient R₀ later Rpos r₀ target I start lo st It sameLabel Iclosed realLabel θ pLip lip₀ lip
    G KG smoothOld gRow Pexact zero rad unitCharge phase ss ch sh oldHarmonic hRead nSmooth jets changeGeom sym pos spin

end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_unit_charge_zero_Gauss_branch_pays_its_own_actual_end_count_and_recognizes_the_same_MP_spacetime_without_any_mixed_count_or_optical_limit_input
