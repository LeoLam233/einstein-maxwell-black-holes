import C30RSeatSpin.StaticDevelopmentAndLapseOnAReallyCountedOriginalOrdinaryEndR2
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_DOC_STATIONARY_ORBIT_IS_PRECONNECTED_AND_THE_GENUINE_SIGNED_SECOND_PROJECTIVE_POTENTIAL_ESCAPES_ON_EVERY_ORIGINAL_SECTION_WITHOUT_AN_INDEPENDENT_MARKED_END_RAW_M117
import TOD2_C30R_ACTUAL_THE_STATIC_DOUBLE_ZERO_BRANCH_EXCLUDES_EVERY_GENUINE_ORIGINAL_DOUBLE_HORIZON_LABEL_DIRECTLY_FROM_ITS_OLD_KOMAR_AND_MAXWELL_M469
import TOD2_C30R_ACTUAL_ONE_TRUE_FINITE_INNER_PRODUCT_FAMILY_AND_ITS_ORIGINAL_OPEN_END_CORE_PAY_THE_STATIC_TOPOLOGY_AND_THE_SAME_SIGNED_OUTER_SCALAR_M466

/-! Remove the auxiliary collar, comparison map, and analytic endpoint
callback from the static recovery. The actual unit-counted references
can have different clocks and radii from those used in optical development,
but the same separated labels identify their physical end filters. At a
double mark, the actual Komar--Maxwell static identity excludes that mark
before choosing any finite end chart. The outer space is the old ADM chart. -/
namespace EMClassification.Tod3.Recovery.C30RSeatSpin
open Set Filter Metric Function Tod4 RestHarmonic SpinClifford PairedGeometry SpinObstruction
open EMClassification.C30RSeatEnds ClassificationInput SpinEnd SwitchedFlux StationaryTransform StationaryRicci StationaryRotation ChartCovariance KNConverse
open MeasureTheory EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
variable {M S Ω : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Ω] [CompactSpace Ω]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem kn_actual_the_true_counted_finite_ends_and_their_original_static_physical_book_supply_the_entire_optical_recovery_callback
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ)
    (mass : 0<D.sameADMMass) {k : ℕ} {u₀ : OrbitSpace H.flow H.outside→ℝ}
    {e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K : RestMassActualOneGraphNativeADMBook H τ D u₀ e) (tag : K.hasNativeWindows)
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (ends : RestMassActualFinitePhysicalGraphEndsWithClosedCore K (Fin k))
    (σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec : ∀q,H.actualOrbitProjection (σ q)=q)
    (C : ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (o : OrbitSpace H.flow H.outside)
    (signed : C.chart o=e ∨ C.chart o=knActualReflectedPhysicalOrbitChart e)
    (R₀ : ℝ) (later : max K.late.R D.productRadius<R₀)
    (I : Fin k→OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×Ω))
    (start low : Fin k→ℝ) (st : ∀i,low i<start i)
    (val : ∀i,(I i).target=Ioi (low i) ×ˢ (univ:Set Ω))
    (sameLabel : ∀i,(I i).source⊆(ends.P i).U)
    (closed : ∀i,IsClosed {q|q∈(I i).source ∧ start i≤(I i q).1})
    (realLabel : ∀i,∃n:ℕ,∀q∈knActualTrueOpenPhysicalInnerTail (ends.P i) n,
      q∈(I i).source ∧ start i≤(I i q).1)
    (R : OriginalC30RSignedDegreeSection H) (c : Fin k→edgeComponents R.sectionSet)
    (pack : ∀i,PhysicalReferenceForOneOriginalMark R (c i))
    (ang : ∀i,Ω≃ₜ↥(c i).val)
    (read : ∀i s,low i<s→∀y:Ω,∃r:↥(Ioo (0:ℝ) (pack i).a),
      r.val=Real.exp (-s) ∧ (I i).symm (s,y)=(pack i).b (r,ang i y))
    (θ : ℝ)
    (staticKomar : ∀x∈H.outside,
      let α:=D.a⁻¹
      let f:= -(H.g x (α • H.T x) (α • H.T x))
      let B:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
      0<f ∧ ∀v w:TVec x,α*actualOriginalKillingTensor H x v w= -2*Real.sqrt f*B x v w)
    (N : OrbitSpace H.flow H.outside→ℝ) (npos : ∀q,0<N q) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let u:=fun q=>Real.log (N q)
    let p:=fun q=> -(knActualDiracSecondPotentialOnTheGenuineSection H D σ q).re
    ContMDiff CutModel RModel ∞ u₀ → ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (C.chart q) q) →
    ∀(Y:OrbitSpace H.flow H.outside→SpaceModel) (F:MetricField M),
    (∀q y,y∈(C.chart q).target→ContDiffAt ℝ ∞ (Y∘(C.chart q).symm) y ∧
      (actualNativeSpatialJacobian (Y∘(C.chart q).symm) y).transpose*
        actualNativeSpatialJacobian (Y∘(C.chart q).symm) y=Real.exp (u ((C.chart q).symm y))^2 • C.metric q y) →
    (∀z,actualRecoveryPremodelOriginalPhysicalTensorPair H D σ C u F z) →
    ∃ A:KnActualStaticEndTopologicalReceipt (C.chart o).symm R₀ k Ω,
      (∀i,∃ pᵢ:SpaceModel,∀U:Set SpaceModel,U∈𝓝 pᵢ→∃s₀:ℝ,∀s≥s₀,∀y,Y (A.cylinder i (s,y))∈U) ∧
      (∀i ε',0<ε'→∃s₀:ℝ,∀s≥s₀,∀y,N (A.cylinder i (s,y))<ε') ∧
      (∀L:ℝ,∃R:ℝ,∀y:SpaceModel,R≤‖y‖→L<p ((C.chart o).symm y)) := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro u p old ss charts Y F reg f
  obtain ⟨A,identity,_,_,outer⟩ :=
    kn_actual_the_same_genuine_open_end_products_and_old_closed_remainder_supply_the_entire_static_topological_book_and_the_true_signed_outer_Ernst_growth
      H D K tag cut ends C o signed R₀ later I start low st val sameLabel closed realLabel old
  have each (i : Fin k) :
      (∃q : SpaceModel,∀U : Set SpaceModel,U∈𝓝 q→∃T : ℝ,
        ∀s≥T,∀y:Ω,Y (A.cylinder i (s,y))∈U) ∧
      (∀a>0,∃T : ℝ,∀s≥T,∀y:Ω,Real.exp (u (A.cylinder i (s,y)))<a) := by
    rcases every_physical_component_is_one_ordinary_sign_or_has_an_actual_double_label R (c i) with
      ⟨l,_,hd⟩ | ⟨up,ord⟩
    · exact False.elim
        (kn_actual_the_same_old_Komar_Maxwell_lapse_identity_excludes_each_true_registered_original_double_horizon_label_without_any_final_graph_trace
          H D θ l.val hd.1 hd.2 staticKomar)
    let J := (I i).transHomeomorph ((Homeomorph.refl ℝ).prodCongr (ang i))
    have same (s:ℝ) (y : ↥(c i).val) :
        J.symm (s,y)=(I i).symm (s,(ang i).symm y) := rfl
    have marker (s:ℝ) (hs:low i<s) (y:↥(c i).val) :
        ∃r:↥(Ioo (0:ℝ) (pack i).a),r.val=Real.exp (-s) ∧ J.symm (s,y)=(pack i).b (r,y) := by
      obtain ⟨r,rr,eq⟩ := read i s hs ((ang i).symm y)
      refine ⟨r,rr,(same s y).trans ?_⟩
      simpa only [Homeomorph.apply_symm_apply] using eq
    have eq (s:ℝ)(y:Ω) : J.symm (s,ang i y)=A.cylinder i (s,y) := by
      rw [same,Homeomorph.symm_apply_apply,identity i]
    obtain ⟨⟨q,hq⟩,hn⟩ :=
      kn_actual_every_counted_original_ordinary_end_has_its_real_static_development_limit_and_vanishing_lapse_without_a_second_collar_hypothesis
        (pack i) up ord J (low i) marker D σ C u F f Y reg ss charts
    constructor
    · refine ⟨q,?_⟩
      intro U hU
      obtain ⟨T,ht⟩ := hq U hU
      refine ⟨T,fun s hs y=>?_⟩
      rw [←eq s y]
      exact ht s hs (ang i y)
    · intro a ap
      obtain ⟨T,ht⟩ := hn a ap
      refine ⟨T,fun s hs y=>?_⟩
      rw [←eq s y]
      exact ht s hs (ang i y)
  refine ⟨A,fun i=>(each i).1,?_,?_⟩
  · intro i a ap
    obtain ⟨T,ht⟩ := (each i).2 a ap
    refine ⟨T,fun s hs y=>?_⟩
    simpa only [u,Real.exp_log (npos _)] using ht s hs y
  · obtain ⟨same,_,_⟩ :=
      kn_actual_the_radial_Dirac_scalar_of_any_true_section_of_the_original_marked_stationary_product_agrees_on_every_orbit_with_the_unbounded_same_ADM_potential H D σ sec mass
    change p=knActualPhysicalOriginalRadialPotential H D at same
    rw [same]
    exact outer

end
end EMClassification.Tod3.Recovery.C30RSeatSpin

#print axioms EMClassification.Tod3.Recovery.C30RSeatSpin.kn_actual_the_true_counted_finite_ends_and_their_original_static_physical_book_supply_the_entire_optical_recovery_callback
