import integration_tod3.ActualPeriodElimination
import integration_tod3.SpinActualASingleSequenceOfGenuineDiracSectionsAndOnePricePowersBothOriginalGeometricRigidityOutputsOnAllCores
import integration_tod3.SpinActualPhysicalScalarTransportResidual
import integration_tod3.SpinActualTheSameOriginalHorizontalGaussBookAndKillingDerivativesGenerateTheNativeThresholdFirstJet
import TOD2_FORWARD_KN_ACTUAL_THE_SAME_FIRST_GAUSS_GEOMETRY_AND_ITS_OWN_TRUE_DIFFERENTIALS_SELECT_THE_ORIGINAL_RADIAL_LOGARITHM_AND_THE_REAL_MAXWELL__H8B6F2D9BFD_M116
import TOD2_C30R_ACTUAL_RESTRICTING_THE_TRUE_NATIVE_SPIN_ATLAS_PRESERVES_ITS_IMPROVED_LOCAL_SECTION_ON_THE_IDENTICAL_ORIGINAL_PHYSICAL_ROOM_M415


/-!
One measured sequence produces the two rigidity inputs on the very same
original section. The price first forces the original Gauss defect to
vanish. On that same atlas the two genuine Killing derivatives then
identify E★−Z/2 with d log(p+N) in every physical frame, before calling
back into the very same local compactness result for the improved
spinor. No flatness or second spinor is assumed in that identification.
-/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Tod4 RestHarmonic SpinClifford SpinEnd
open PairedGeometry EMClassification.PairedFlux
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

variable {Q:Type*} [TopologicalSpace Q]

theorem kn_actual_zero_price_in_the_same_native_Gauss_book_measures_its_own_transport_electric_field_as_the_true_logarithmic_gradient_in_every_original_room
    (conn:IsPreconnected (univ:Set Q)) {A:ActualSpatialMetricAtlas Q}
    {t R:Q→ℝ} {E Z:RestActualSpatialDivergenceField A}
    (G:ActualUnreflectedPhysicalPairedGeometry t R E Z) (J:ActualHorizontalPairedFirstGeometry G)
    (sy:∀q y,y∈(A.chart q).target→∀i j,A.metric q y i j=A.metric q y j i)
    (pos:∀q y,y∈(A.chart q).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric q y) v)
    (defect:∀q,defectQuadratic (G.S q)=0)
    (np:∀q,0<(G.S q).n) (i:ℕ→Q)
    (limitN:Tendsto (fun m=>(G.S (i m)).n) atTop (𝓝 0))
    (far:∃q,0<(G.S q).p) :
    let p:=fun q=>(G.S q).p
    let N:=fun q=>(G.S q).n
    let u:=fun q=>Real.log (p q+N q)
    (∀q,J.K q=0 ∧ E.divergence q=0) ∧
    ∃d:ℝ,0≤d ∧ (∀q,p q^2-N q^2=d^2 ∧ 0<p q) ∧
      ∀q y,y∈(A.chart q).target →
        HasFDerivAt (u∘(A.chart q).symm)
          ((N ((A.chart q).symm y))⁻¹ • fderiv ℝ (p∘(A.chart q).symm) y) y ∧
        actualPhysicalTransportNativeEPlus E Z q y=actualNativeFrameD (A.metric q) (u∘(A.chart q).symm) y := by
  intro p N u
  have van := fun q=>actual_zero_defect_fields (G.S q) (defect q)
  obtain ⟨kv,d,d₀,gap,jet,lower⟩:=
    kn_actual_the_physical_unreflected_Gauss_and_Killing_data_of_a_genuine_finite_face_choose_the_global_radial_logarithm_and_metric_Maxwell_gradient_without_a_cylinder_exhaustion_or_any_separate_unsigned_gap_equation
      conn G J.K J.Ksq p N (fun _=>⟨rfl,rfl⟩) J.potential J.lapse
      (fun q=>sy q _ ((A.chart q).map_source (A.memSource q)))
      (fun q=>pos q _ ((A.chart q).map_source (A.memSource q)))
      van J.pSmooth J.nSmooth np i limitN far
  have z0(q:Q):Z.vector q (A.chart q q)=0 := by
    apply WithLp.ofLp_injective
    change (Z.vector q (A.chart q q)).ofLp=(0:Tangent)
    rw [G.rotation q,(van q).2.2.2.1]
    have z : cross3 (G.X q) (0:V3)=0 := by
      ext j
      fin_cases j <;> simp [cross3]
    rw [z,Matrix.mulVec_zero]
  refine ⟨kv,d,d₀,gap,fun q y hy=>⟨jet q y hy,?_⟩⟩
  let x:Q:=(A.chart q).symm y
  have hx:x∈(A.chart q).source:=(A.chart q).map_target hy
  have z : Z.vector q y=0 := by
    have move := Z.changes x q x ⟨A.memSource x,hx⟩
    rw [z0 x,map_zero,(A.chart q).right_inv hy] at move
    exact move.symm
  let h:=A.metric q y
  let f:=u∘(A.chart q).symm
  let v:Tangent:=fun j=>fderiv ℝ f y (endUnitAxis j)
  have paid:h.mulVec (E.vector q y).ofLp=v := by
    funext j
    change (∑ k:Ix3,h j k*E.vector q y k)=fderiv ℝ f y (endUnitAxis j)
    rw [(jet q y hy).fderiv]
    exact (lower q y hy j).symm
  have inv:IsUnit h.det:=isUnit_iff_ne_zero.mpr (A.metricPositive q y hy).ne'
  have value:(E.vector q y).ofLp=h⁻¹.mulVec v:=by
    calc
      (E.vector q y).ofLp=(h⁻¹*h).mulVec (E.vector q y).ofLp := by
        rw [Matrix.nonsing_inv_mul h inv,Matrix.one_mulVec]
      _=h⁻¹.mulVec (h.mulVec (E.vector q y).ofLp) := by rw [Matrix.mulVec_mulVec]
      _=h⁻¹.mulVec v := congrArg (fun a:Tangent=>h⁻¹.mulVec a) paid
  have axis (j:Ix3):horizontalSpatialAxis j=endUnitAxis j := by
    ext k
    change (if k=j then (1:ℝ) else 0)=(if j=k then 1 else 0)
    by_cases d:j=k
    · subst k
      simp
    · simp [d,Ne.symm d]
  have read : (fun k:Ix3=>normCutSpatialPartial f y k)=v := by
    funext k
    simp only [normCutSpatialPartial,axis,v]
  unfold actualPhysicalTransportNativeEPlus actualPhysicalTransportEPlusVector actualNativeFrameD actualNativeFrameCovector
  rw [z,smul_zero,sub_zero,value,Matrix.mulVec_mulVec,actual_spin_coframe_times_inverse_metric h (sy q y hy) (pos q y hy),read]

section Measured
variable [MeasurableSpace Q] [BorelSpace Q] [Nonempty Q]
  [SecondCountableTopology Q] [T2Space Q] [LocallyCompactSpace Q]

theorem kn_actual_the_single_native_Dirac_sequence_for_the_same_Gauss_book_produces_both_zero_defect_and_the_improved_logarithmic_spinors_for_the_actual_original_quotient
    (conn:IsPreconnected (univ:Set Q)) {A:ActualSpatialMetricAtlas Q}
    {t R:Q→ℝ} {E Z:RestActualSpatialDivergenceField A}
    (G:ActualUnreflectedPhysicalPairedGeometry t R E Z) (J:ActualHorizontalPairedFirstGeometry G)
    (sy:∀q y,y∈(A.chart q).target→∀i j,A.metric q y i j=A.metric q y j i)
    (pos:∀q y,y∈(A.chart q).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric q y) v)
    (np:∀q,0<(G.S q).n) (i:ℕ→Q)
    (limitN:Tendsto (fun m=>(G.S (i m)).n) atTop (𝓝 0)) (far:∃q,0<(G.S q).p)
    (F:ActualC30RMarkedSpinLift A) (W:ActualOneOriginalGrowingDiracSequence F)
    (cores:∀q,Nonempty (ActualOneOriginalDiracSequenceCoreAt F W G.S (actualPhysicalTransportNativeEPlus E Z) q)) :
    let u:=fun q=>Real.log ((G.S q).p+(G.S q).n)
    (∀q,defectQuadratic (G.S q)=0) ∧
    (∀q,J.K q=0 ∧ E.divergence q=0) ∧
    ∀q,Nonempty (ActualLocalImprovedLimitAtPoint A u q) := by
  intro u
  obtain ⟨van,improve⟩:=
    actual_spin_one_sequence_and_its_original_measured_price_erase_the_true_fields_everywhere_and_produce_the_positive_improved_spin_after_electric_identification
      F W G.S (actualPhysicalTransportNativeEPlus E Z) u sy pos cores
  have zero:∀q,defectQuadratic (G.S q)=0 := by
    intro q
    obtain ⟨hK,hE,hB,hc,_⟩:=van q
    simp [defectQuadratic,hK,hE,hB,hc,sq3,dot3]
  obtain ⟨kv,d,d₀,gap,read⟩:=
    kn_actual_zero_price_in_the_same_native_Gauss_book_measures_its_own_transport_electric_field_as_the_true_logarithmic_gradient_in_every_original_room
      conn G J sy pos zero np i limitN far
  exact ⟨zero,kv,improve (fun q y hy=>(read q y hy).2)⟩

theorem kn_actual_one_measured_sequence_on_the_true_restriction_of_the_physical_atlas_gives_the_same_zero_book_and_the_original_improved_spinors_without_a_second_dirac_problem
    (conn:IsPreconnected (univ:Set Q)) {A B:ActualSpatialMetricAtlas Q}
    {t R:Q→ℝ} {E Z:RestActualSpatialDivergenceField A} {E' Z':RestActualSpatialDivergenceField B}
    (G:ActualUnreflectedPhysicalPairedGeometry t R E Z)
    (G':ActualUnreflectedPhysicalPairedGeometry t R E' Z') (J':ActualHorizontalPairedFirstGeometry G')
    (same:∀q,B.metric q=A.metric q ∧ (B.chart q:Q→SpaceModel)=A.chart q ∧
      ((B.chart q).symm:SpaceModel→Q)=(A.chart q).symm)
    (inside:∀q,(B.chart q).source⊆(A.chart q).source ∧ (B.chart q).target⊆(A.chart q).target)
    (slots:G'.S=G.S)
    (sy:∀q y,y∈(A.chart q).target→∀i j,A.metric q y i j=A.metric q y j i)
    (pos:∀q y,y∈(A.chart q).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric q y) v)
    (np:∀q,0<(G.S q).n) (i:ℕ→Q)
    (limitN:Tendsto (fun m=>(G.S (i m)).n) atTop (𝓝 0)) (far:∃q,0<(G.S q).p)
    (F:ActualC30RMarkedSpinLift B) (W:ActualOneOriginalGrowingDiracSequence F)
    (cores:∀q,Nonempty (ActualOneOriginalDiracSequenceCoreAt F W G'.S (actualPhysicalTransportNativeEPlus E' Z') q)) :
    let u:=fun q=>Real.log ((G.S q).p+(G.S q).n)
    (∀q,defectQuadratic (G.S q)=0) ∧
    ∀q,Nonempty (ActualLocalImprovedLimitAtPoint A u q) := by
  intro u
  have sb:∀q y,y∈(B.chart q).target→∀i j,B.metric q y i j=B.metric q y j i:=by
    intro q y hy i j
    rw [(same q).1]
    exact sy _ _ ((inside q).2 hy) i j
  have pb:∀q y,y∈(B.chart q).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (B.metric q y) v:=by
    intro q y hy v vn
    rw [(same q).1]
    exact pos _ _ ((inside q).2 hy) v vn
  have NB:∀q,0<(G'.S q).n:=by rw [slots];exact np
  have lb:Tendsto (fun m=>(G'.S (i m)).n) atTop (𝓝 0):=by rw [slots];exact limitN
  have fb:∃q,0<(G'.S q).p:=by rw [slots];exact far
  obtain ⟨zero,_,improved⟩:=
    kn_actual_the_single_native_Dirac_sequence_for_the_same_Gauss_book_produces_both_zero_defect_and_the_improved_logarithmic_spinors_for_the_actual_original_quotient
      conn G' J' sb pb NB i lb fb F W cores
  rw [slots] at zero improved
  refine ⟨zero,fun q=>?_⟩
  obtain ⟨L⟩:=improved q
  obtain ⟨L₀,_,_,_⟩:=
    kn_actual_a_true_improved_spin_germ_on_the_restricted_native_atlas_is_the_same_improved_germ_on_its_original_physical_chart_without_a_new_spinor
      A B same inside u q L
  exact ⟨L₀⟩
end Measured
end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.kn_actual_one_measured_sequence_on_the_true_restriction_of_the_physical_atlas_gives_the_same_zero_book_and_the_original_improved_spinors_without_a_second_dirac_problem
