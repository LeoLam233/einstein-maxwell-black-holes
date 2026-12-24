import C30RSeatEndsEachPureOriginalCountedSourceKeepsTheSameSignedSpacetimeInversesAndItsWholeSeparatedForwardOwnershipOverTheNativeAngularComponentR7
import C30RSeatSpin.OriginalPureMaterialReferenceKeepsItsOwnHorizonAtTheLimitOfItsPositiveTube
import C30RSeatSpin.OriginalOrdinaryMaterialFacePaysItsOwnStaticOpticalDecayWithoutGlobalScreenGram

/-! The same physical D that supplies the native R20 counting
source reads both its own positive exponential and its static
optical limit. The witnesses are chosen before the static fields.
No separately selected zero face, global Gram or second end
matching occurs in the reading of D.b. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Topology Tod4 RestHarmonic SpinClifford PairedGeometry
open C30RSeatEnds ChartCovariance
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem kn_actual_the_same_pure_counting_packet_from_the_original_section_owns_its_static_development_and_lapse_rates_on_every_real_deep_material_ray
    {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H) (c:edgeComponents R.sectionSet) (up:Bool)
    (one:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)) :
    let Q:=OrbitSpace H.flow H.outside
    letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    ∃ D:PhysicalReferenceForOneOriginalMark R c,
      (∃s>0,s≤D.use ∧ InjOn D.g {z|z.1.val<s}) ∧
      (∀(B:∀x∈H.outside,OriginalLocalExteriorBranchPair H.outside x)
       (W:Set (ActualS1OriginalLabel H)),IsOpen W→(∀y:↥c.val,y.val.val∈W)→
        ∃d>0,d≤D.use ∧ ∀x:↥(Ioo (0:ℝ) D.a)×↥c.val,x.1.val<d→
          originalActualExteriorCanonicalInterior H.outside B (D.g x)∈W) ∧
      ∀ {τ:ℝ} (A:RestActualOriginalPhysicalEndReceipt H τ) (σ:Q→H.actualOutsideOpen)
        (C:ActualSpatialMetricAtlas Q) (u:Q→ℝ) (F:MetricField M),
        (∀z,actualRecoveryPremodelOriginalPhysicalTensorPair H A σ C u F z) →
        ∀ (Y:Q→SpaceModel),
        (∀q y,y∈(C.chart q).target→ContDiffAt ℝ ∞ (Y∘(C.chart q).symm) y ∧
          (actualNativeSpatialJacobian (Y∘(C.chart q).symm) y).transpose*
            actualNativeSpatialJacobian (Y∘(C.chart q).symm) y=
              Real.exp (u ((C.chart q).symm y))^2 • C.metric q y) →
        ContMDiff CutModel STModel ∞ σ →
        (∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (C.chart q) q) →
        ∃ p:SpaceModel,∃T≥0,∃B≥0,∃L≥0,∀s≥T,∀y:↥c.val,
          ∃z:↥(Ioo (0:ℝ) D.a),z.val=Real.exp (-s) ∧
            ‖Y (D.b (z,y))-p‖≤B*Real.exp (-(1/2:ℝ)*s) ∧
            Real.exp (u (D.b (z,y)))≤L*Real.exp (-(1/2:ℝ)*s) := by
  classical
  intro Q
  letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  let Ξ:=c.val
  let Hp:=if up then H else H.horizonTimeReverse
  let oldMark:=fun y:Ξ=>y.val.val.point
  obtain ⟨D,ch,u₀,V,N,ε,ep,aε,man,ps,us,vs,old,proj,graph,inside,move,signed,trace,area,price,thin,ownership⟩:=
    a_pure_original_component_owns_one_counted_packet_its_two_actual_spacetime_inverses_and_the_forward_separated_ownership_of_the_entire_positive_section R c up one
  letI : ChartedSpace (ℝ×ℝ) Ξ := ch
  letI : IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ Ξ := man
  let I:=𝓘(ℝ,ℝ×ℝ)
  let K:=RModel.prod I
  let K₄:=RModel.prod K
  let J:=fun z:ℝ×(ℝ×Ξ)=>Hp.actualExpBase (V z.2,z.1 • N z.2)
  letI : T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨l,lc⟩:=c.property
  have card:=((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l)
  have compact:IsCompact Ξ:=by
    change IsCompact c.val
    rw [←lc]
    exact card.2.1
  have connected:IsConnected Ξ:=by
    change IsConnected c.val
    rw [←lc]
    exact card.2.2.1
  letI : CompactSpace ↥Ξ := isCompact_iff_compactSpace.mp compact
  letI : PreconnectedSpace ↥Ξ := isPreconnected_iff_preconnectedSpace.mp connected.isPreconnected
  obtain ⟨x,xΞ⟩:=connected.nonempty
  let a:Ξ:=⟨x,xΞ⟩
  obtain ⟨zero,_,truth⟩:=
    the_fixed_pure_material_exponential_recovers_the_actual_ordinary_horizon_and_original_stationary_tangent_at_its_own_zero_radius
      H up D.P oldMark u₀ V N old (fun y=>one y.val y.property) us.continuous ps vs ε ep inside move
  have genuine(w:ℝ×Ξ):V w∈closure H.outside:=(truth w).2.1
  have ordinary(w:ℝ×Ξ):V w∈(if up then H.Hplus else H.Hminus):=by
    have o:V w∈Hp.Hplus:=(truth w).1
    cases up
    · exact ⟨H.horizonTimeReverse_future_horizon ▸ o.1,H.horizonTimeReverse_chronoFuture ▸ o.2⟩
    · exact o
  obtain ⟨δ,δp,rooms⟩:=signed
  let ε₁:=min δ ε
  have εp:0<ε₁:=lt_min δp ep
  have js(r:ℝ)(hr:r∈Ioo (-ε₁) ε₁)(y:Ξ):ContMDiffAt K₄ STModel ∞ J (r,(0,y)):=by
    have inδ:r∈Ioo (-δ) δ:=
      ⟨(neg_le_neg (min_le_left δ ε)).trans_lt hr.1,hr.2.trans_le (min_le_left δ ε)⟩
    obtain ⟨U,pU,_,actual⟩:=rooms r inδ y
    exact (actual _ pU).1
  have en(r:ℝ)(hr:r∈Ioo (0:ℝ) ε₁):∀w,J (r,w)∈H.outside:=
    inside r ⟨hr.1,hr.2.trans_le (min_le_right δ ε)⟩
  refine ⟨D,thin,ownership,?_⟩
  intro τ A σ C u F inv Y reg σs cs
  obtain ⟨p,T,T0,B,B0,L,L0,limit,_⟩:=
    kn_actual_the_same_original_ordinary_face_gives_its_static_optical_development_and_lapse_limit_from_its_true_transverse_kernel
      H A σ C u F inv Y reg V J a ε₁ εp up ordinary zero genuine en σs cs vs js (fun w=>(truth w).2.2)
  let T₁:=max T (-Real.log D.a+1)
  refine ⟨p,T₁,T0.trans (le_max_left _ _),B,B0,L,L0,?_⟩
  intro s since y
  have positive:0<D.a:=D.positive.trans_le D.bound
  have below:-Real.log D.a<s:=(lt_add_one _).trans_le ((le_max_right _ _).trans since)
  have expBelow:Real.exp (-s)<D.a:=by
    have hp:-s<Real.log D.a:=by linarith only [below]
    exact (Real.exp_lt_exp.mpr hp).trans_eq (Real.exp_log positive)
  let z:↥(Ioo (0:ℝ) D.a):=⟨Real.exp (-s),Real.exp_pos _,expBelow⟩
  have sinceT:T≤s:=(le_max_left _ _).trans since
  obtain ⟨physical,toOrbit⟩:=proj (z,y)
  let e:H.actualOutsideOpen:=⟨J (Real.exp (-s),(0,y)),physical⟩
  have orbit:D.b (z,y)=H.actualOrbitProjection e:=toOrbit
  have yread:
      actualRecoveryExtendDOC H (0:SpaceModel) (Y∘H.actualOrbitProjection)
        (J (Real.exp (-s),(0,y)))=Y (D.b (z,y)) :=by
    rw [orbit]
    exact actual_recovery_extended_DOC_read_on_its_physical_source H _ _ e
  have nread:actualRecoveryOriginalOrbitLapse H u (J (Real.exp (-s),(0,y)))=
      Real.exp (u (D.b (z,y))) :=by
    rw [orbit]
    exact actual_recovery_extended_DOC_read_on_its_physical_source H _ _ e
  obtain ⟨_,lY,lN⟩:=limit s sinceT y
  refine ⟨z,rfl,?_,?_⟩
  · rw [←yread]
    exact lY
  · rw [←nread]
    exact lN

#print axioms kn_actual_the_same_pure_counting_packet_from_the_original_section_owns_its_static_development_and_lapse_rates_on_every_real_deep_material_ray
end
end EMClassification.Tod3.Recovery
