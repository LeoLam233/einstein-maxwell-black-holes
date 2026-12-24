import TOD2_C30R_ACTUAL_THE_CLOSED_COMPACT_REMAINDER_OF_THE_GENUINE_OPEN_ENDS_PAYS_ALL_NAMED_TAILS_THE_POSITIVE_OLD_ADM_MASS_AND_THE_ONE_ORIGINAL_DYONIC_PHASE_M420
import TOD2_C30R_ACTUAL_THE_SAME_MEASURED_DIRAC_SEQUENCE_GIVES_ZERO_ORIGINAL_GAUSS_DEFECT_AND_THE_EXACT_ELECTRIC_GRADIENT_WITH_THE_IMPROVED_PHYSICAL_SPINORS_M426_R2
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_DOC_STATIONARY_ORBIT_IS_PRECONNECTED_AND_THE_GENUINE_SIGNED_SECOND_PROJECTIVE_POTENTIAL_ESCAPES_ON_EVERY_ORIGINAL_SECTION_WITHOUT_AN_INDEPENDENT_MARKED_END_RAW_M117


/-! The same genuine inner end gives the vanishing lapse sequence used
both by the unreflected Gauss identity and by the local improved limit.
It is taken from its own corrected cofinal tails, not chosen in an
unidentified end or on the different old maximal lapse. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Tod4 RestHarmonic SpinClifford SpinEnd
open PairedGeometry EMClassification.PairedFlux
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_one_named_original_inner_collar_supplies_its_own_escaping_zero_lapse_sequence_without_any_connectedness_of_the_individual_tails
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    {I:Type*} [Fintype I]
    {height:OrbitSpace H.flow H.outside→ℝ} {e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K:RestMassActualOneGraphNativeADMBook H τ D height e) (ends:RestMassActualFinitePhysicalGraphEndsWithClosedCore K I)
    (i:I) :
    let Q:=OrbitSpace H.flow H.outside
    let T:=knActualTrueOpenPhysicalInnerTail (ends.P i)
    ∃ x:ℕ→Q,(∀n,x n∈T n) ∧
      (∀n,∀ᶠ m in atTop,x m∈T n) ∧
      (∀ A:Set Q,IsCompact A→∀ᶠ m in atTop,x m∉A) ∧
      ∀ N:Q→ℝ,(∀q,0≤N q)→(∀ ε>0,∃n,∀q∈T n,N q<ε)→Tendsto (N∘x) atTop (𝓝 0) := by
  classical
  intro Q T
  let P:=ends.P i
  have ne(n:ℕ):(T n).Nonempty:=by
    obtain ⟨q,hq,deep⟩:=ends.deep i (P.base+(n:ℝ)+1)
    exact ⟨q,hq,(lt_add_one _).trans_le deep⟩
  choose x hx using ne
  have nar : Antitone T := by
    intro n m h q hq
    have nm : (n:ℝ)≤(m:ℝ):=Nat.cast_le.mpr h
    have deep:P.base+(m:ℝ)<P.σ q:=hq.2
    refine ⟨hq.1,?_⟩
    change P.base+(n:ℝ)<P.σ q
    linarith only [deep,nm]
  have eventuallyIn(n:ℕ):∀ᶠ m in atTop,x m∈T n := by
    filter_upwards [eventually_ge_atTop n] with m h
    exact nar h (hx m)
  refine ⟨x,hx,eventuallyIn,?_,?_⟩
  · intro K₀ ca
    let D₀:Set Q:={q|q∈P.U ∧ P.base≤P.σ q}
    have Dc:IsClosed D₀:=P.closedTail _ (sub_le_self _ zero_le_one)
    have KD:IsCompact (K₀∩D₀):=ca.inter_right Dc
    have cc:ContinuousOn P.σ (K₀∩D₀):=
      fun q h=>(P.written_coordinate_continuous_at_actual_point q h.2.1).continuousWithinAt
    obtain ⟨B,price⟩:=(KD.image_of_continuousOn cc).bddAbove
    obtain ⟨n,hn⟩:=exists_nat_gt (B-P.base)
    filter_upwards [eventually_ge_atTop n] with m hm
    intro inside
    have h:=hx m
    have deep:P.base+(m:ℝ)<P.σ (x m):=h.2
    have d₀:x m∈D₀:=⟨h.1,(le_add_of_nonneg_right (Nat.cast_nonneg m)).trans deep.le⟩
    have val:P.σ (x m)≤B:=price ⟨x m,⟨inside,d₀⟩,rfl⟩
    linarith only [deep,hn,show (n:ℝ)≤(m:ℝ) from Nat.cast_le.mpr hm,val]
  · intro N nn low
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨n,hn⟩:=low ε ep
    filter_upwards [eventuallyIn n] with m hm
    rw [Function.comp_apply,Real.dist_eq,sub_zero,abs_of_nonneg (nn (x m))]
    exact hn _ hm

theorem kn_actual_the_same_original_Gauss_and_Dirac_books_consume_one_named_inward_collar_and_its_own_closed_depth_escape_without_a_connected_end_atlas
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    {I:Type*} [Fintype I]
    {height:OrbitSpace H.flow H.outside→ℝ} {e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K:RestMassActualOneGraphNativeADMBook H τ D height e) (ends:RestMassActualFinitePhysicalGraphEndsWithClosedCore K I)
    (j:I) :
    let Q:=OrbitSpace H.flow H.outside
    letI:T2Space Q:=H.actualOutsideOrbitT2
    letI:MeasurableSpace Q:=borel Q
    letI:BorelSpace Q:=⟨rfl⟩
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Nonempty Q:=⟨K.p⟩
    letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
    letI:LocallyCompactSpace Q:=ChartedSpace.locallyCompactSpace SpaceModel Q
    ∀ {A B:ActualSpatialMetricAtlas Q} {t R:Q→ℝ}
      {E Z:RestActualSpatialDivergenceField A} {E' Z':RestActualSpatialDivergenceField B}
      (G:ActualUnreflectedPhysicalPairedGeometry t R E Z)
      (G':ActualUnreflectedPhysicalPairedGeometry t R E' Z') (J':ActualHorizontalPairedFirstGeometry G'),
    let p:=fun q=>(G.S q).p
    let N:=fun q=>(G.S q).n
    let u:=fun q=>Real.log (p q+N q)
    (∀q,B.metric q=A.metric q ∧ (B.chart q:Q→SpaceModel)=A.chart q ∧
      ((B.chart q).symm:SpaceModel→Q)=(A.chart q).symm) →
    (∀q,(B.chart q).source⊆(A.chart q).source ∧ (B.chart q).target⊆(A.chart q).target) →
    G'.S=G.S →
    (∀q y,y∈(A.chart q).target→∀a b,A.metric q y a b=A.metric q y b a) →
    (∀q y,y∈(A.chart q).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric q y) v) →
    (∀q,0<N q) → (∃q,0<p q) →
    (∀ ε>0,∃n,∀q∈knActualTrueOpenPhysicalInnerTail (ends.P j) n,N q<ε) →
    ∀ (F:ActualC30RMarkedSpinLift B) (W:ActualOneOriginalGrowingDiracSequence F),
    (∀q,Nonempty (ActualOneOriginalDiracSequenceCoreAt F W G'.S (actualPhysicalTransportNativeEPlus E' Z') q)) →
    (∀q,defectQuadratic (G.S q)=0) ∧
    (∀q,Nonempty (ActualLocalImprovedLimitAtPoint A u q)) ∧
    ∃x:ℕ→Q,(∀n,x n∈knActualTrueOpenPhysicalInnerTail (ends.P j) n) ∧
      (∀ A:Set Q,IsCompact A→∀ᶠ n in atTop,x n∉A) ∧ Tendsto (N∘x) atTop (𝓝 0) := by
  let _ : T2Space (OrbitSpace H.flow H.outside) := H.actualOutsideOrbitT2
  let _ : MeasurableSpace (OrbitSpace H.flow H.outside) := borel _
  let _ : BorelSpace (OrbitSpace H.flow H.outside) := ⟨rfl⟩
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  let _ : Nonempty (OrbitSpace H.flow H.outside) := ⟨K.p⟩
  let _ : SecondCountableTopology (OrbitSpace H.flow H.outside) := H.actualOutsideOrbitSecondCountable
  let _ : LocallyCompactSpace (OrbitSpace H.flow H.outside) := ChartedSpace.locallyCompactSpace SpaceModel _
  intro Q A B t R E Z E' Z' G G' J' p N u same inside slots sy pos np far low F W cores
  obtain ⟨x,native,_,away,limits⟩:=
    kn_actual_one_named_original_inner_collar_supplies_its_own_escaping_zero_lapse_sequence_without_any_connectedness_of_the_individual_tails H D K ends j
  have limitN:=limits N (fun q=>(np q).le) low
  have conn:IsPreconnected (univ:Set Q):=
    kn_actual_the_whole_original_orbit_of_the_standard_outer_communications_domain_is_preconnected_without_any_future_slice_or_choice_of_end_model H
  obtain ⟨zero,improved⟩:=
    kn_actual_one_measured_sequence_on_the_true_restriction_of_the_physical_atlas_gives_the_same_zero_book_and_the_original_improved_spinors_without_a_second_dirac_problem
      conn G G' J' same inside slots sy pos np x limitN far F W cores
  exact ⟨zero,improved,x,native,away,limitN⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_original_Gauss_and_Dirac_books_consume_one_named_inward_collar_and_its_own_closed_depth_escape_without_a_connected_end_atlas
