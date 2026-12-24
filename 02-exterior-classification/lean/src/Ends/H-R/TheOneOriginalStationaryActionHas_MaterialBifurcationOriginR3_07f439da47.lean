import C30RSeatEndsOnTheEntireGenuineMixedFiniteEdgeTheOneOriginalStationaryActionIsAnAllTimeIsometryOfItsOwnSmoothPhysicalAngularMetricR4
import C30RSeatEndsTheActualSmoothPositiveAngularFormInItsOwnFiniteDimensionalChartsSuppliesItsIntrinsicRiemannianMetricOnTheOriginalLabelSpaceR4
import C30RSeatEndsAnActualCompactMixedAngularComponentWithMissingOriginsIsWhollyFixedOrHasAPositiveExactReturnAtAMarkWithNonzeroGenuineGeneratorR5
import C30RSeatEndsTod6.C30RSeatEndsAnExactOriginalAngularReturnAtANonstationaryMarkHasIdentityFirstJetAfterTwoTrueTimeStepsForItsGenuinePositivePhysicalFormR6
import C30RSeatEndsFirstJetRigidityOfTheSmoothPhysicalAngularMetricInTheChosenChartPropagatesOverTheWholeGenuineConnectedLabelComponentR5

open Set Filter Function Manifold Bundle
open scoped Manifold Topology ContDiff ENNReal NNReal
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The common return used in the missing-origin paragraph of §5 is
constructed on the ORIGINAL separated component, including every missing
mark, from the actual smooth action, positive physical metric and intrinsic
distance to an invariant closed subset. No period, fixed first jet,
completeness of the affine rays, or full registration of the corner origins
is input.  The last two conclusions state the actual maximal-ray readback
at every point, and the true stationary return of each existing original
material corner point. -/
theorem the_original_proper_degree_section_itself_supplies_a_common_positive_true_stationary_period_on_each_mixed_component_whose_material_origin_set_is_nontrivial_and_proper
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H):
    let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
    ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
      IsOpen U ∧ doubleEdgeOf R⊆U ∧ (∀s x,P s x∈U↔x∈U) ∧ NativeMixedLabelDynamics R P k U b ∧
      (∀x:U,∀n:X,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 n.val↔n=b x) ∧
      (∀x:U,∀s,∀z:U,z.val=P s x.val→b z=H.originalDoubleKillingLabel s (b x)) ∧
      ∀c:edgeComponents R.sectionSet,(c.val∩U).Nonempty→(c.val\U).Nonempty→
        ∃T:ℝ,0<T ∧ (∀x∈c.val,P T x=x) ∧
          (∀x∈c.val,Relation.ReflTransGen H.OriginalSignedGeneratorReadStep
            ((k x).1,H.stationaryPhase T (k x).2) (k x)) ∧
          ∀x:U,x.val∈c.val→H.originalDoubleKillingLabel T (b x)=b x:=by
  classical
  intro E X
  let I:=𝓘(ℝ,RealAnglePlane)
  obtain ⟨P,k,U,b,op,cover,inv,dyn,origin,equivar,A,ch,γ,man,pos,sym,joint,isom,chosen,_,_,read,_,smooth⟩:=
    the_original_degree_section_has_a_single_global_smooth_isometric_angular_action_on_its_entire_mixed_edge_with_the_true_signed_labels_and_the_equivariant_material_origin_on_its_genuine_open_region R
  letI :ChartedSpace RealAnglePlane E:=ch
  letI :IsManifold I ∞ E:=man
  letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  letI :T2Space E:=inferInstanceAs (T2Space (edgeOf R.sectionSet))
  letI :CompactSpace E:=isCompact_iff_compactSpace.mp R.mixed.1
  let G : E → RealAnglePlane → RealAnglePlane →L[ℝ] RealAnglePlane →L[ℝ] ℝ :=
    fun i y => H.actualOrdinarySectionForm (A i).write y
  have price:∀i x,x∈(chartAt RealAnglePlane i).source→∀u v,γ x u v=G i (chartAt RealAnglePlane i x)
      (mfderiv I I (chartAt RealAnglePlane i) x u) (mfderiv I I (chartAt RealAnglePlane i) x v):=by
    intro i;rw [chosen i];exact read i
  have scalar:∀i x,x∈(chartAt RealAnglePlane i).target→∀u v,ContDiffAt ℝ ∞ (fun t=>G i t u v) x:=by
    intro i;rw [chosen i];exact smooth i
  have slots(i:E)(x:RealAnglePlane)(hx:x∈(chartAt RealAnglePlane i).target):ContDiffAt ℝ ∞ (G i) x:=by
    have all:ContDiffOn ℝ ∞ (G i) (chartAt RealAnglePlane i).target:=by
      apply contDiffOn_clm_apply.mpr
      intro u;apply contDiffOn_clm_apply.mpr
      intro v y hy;exact (scalar i y hy u v).contDiffWithinAt
    exact all.contDiffAt ((chartAt RealAnglePlane i).open_target.mem_nhds hx)
  obtain ⟨g,exactG⟩:=a_positive_physical_bilinear_form_read_smoothly_in_the_actual_angular_chart_at_each_point_yields_a_genuine_smooth_riemannian_metric_with_that_exact_inner_product γ sym pos G price scalar
  refine ⟨P,k,U,b,op,cover,inv,dyn,origin,equivar,?_⟩
  intro c here missing
  obtain ⟨l,cl⟩:=c.property
  obtain ⟨oc,cc,cn⟩:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l
  have cO:IsClopen c.val:=cl ▸ oc
  have cK:IsCompact c.val:=cl ▸ cc
  have cC:IsConnected c.val:=cl ▸ cn.1
  have pres(s:ℝ)(x:c.val):P s x.val∈c.val:=by
    let f:=fun t:ℝ=>P t x.val
    have fc:Continuous f:=dyn.motion.comp (continuous_id.prodMk continuous_const)
    have sub:range f⊆connectedComponent x.val:=(isPreconnected_range fc).subset_connectedComponent ⟨0,dyn.zero x.val⟩
    exact cO.connectedComponent_subset x.property (sub ⟨s,rfl⟩)
  let W:Set c.val:=(Subtype.val:c.val→E)⁻¹' Uᶜ
  have wc:IsClosed W:=op.isClosed_compl.preimage continuous_subtype_val
  obtain ⟨m,hm,hmU⟩:=missing
  obtain ⟨n,hn,hnU⟩:=here
  have w0:W.Nonempty:=⟨⟨m,hm⟩,hmU⟩
  have w1:Wᶜ.Nonempty:=⟨⟨n,hn⟩,fun h=>h hnU⟩
  have vi:∀s (x:c.val),(⟨P s x.val,pres s x⟩:c.val)∈W↔x∈W:=fun s x=>not_congr (inv s x.val)
  have tensor(s:ℝ)(x:E)(v:RealAnglePlane):g.inner (P s x) (mfderiv I I (P s) x v) (mfderiv I I (P s) x v)=g.inner x v v:=by rw [exactG];exact (isom s).2 x v v
  obtain ⟨T,tp,period⟩:∃T:ℝ,0<T ∧ ∀x∈c.val,P T x=x:=by
    rcases every_genuine_mixed_component_with_a_nontrivial_closed_region_of_missing_origins_is_fixed_entirely_or_has_a_true_positive_exact_return_at_a_mark_with_nonzero_stationary_generator g.toContinuousRiemannianMetric P dyn.add dyn.zero joint tensor c.val cO.isOpen cC cK pres W wc w0 w1 vi with fixed|⟨x,t,tpos,ret,move⟩
    · exact ⟨1,zero_lt_one,fun y hy=>fixed 1 ⟨y,hy⟩⟩
    · have gp(u v:RealAnglePlane):γ x.val (mfderiv I I (P t) x.val u) (mfderiv I I (P t) x.val v)=γ x.val u v:=by
        have h:=(isom t).2 x.val u v;rw [ret] at h;exact h
      obtain ⟨rt,jt⟩:=doubling_the_positive_exact_time_of_a_real_nonzero_angular_orbit_gives_the_identity_physical_first_jet_at_that_same_mark P dyn.add dyn.zero joint x.val t ret move (γ x.val) (pos x.val) gp
      exact ⟨t+t,add_pos tpos tpos,an_original_smooth_physical_angular_isometry_with_one_fixed_first_jet_fixes_its_entire_real_connected_component γ G pos sym price slots (P (t+t)) (isom _).1 (isom _).2 c.val cC x.val x.property rt jt⟩
  refine ⟨T,tp,period,?_,?_⟩
  · intro y hy;exact (dyn.realizes T y y).2 (period y hy).symm
  · intro y hy;exact (equivar y T y (period y.val hy).symm).symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_proper_degree_section_itself_supplies_a_common_positive_true_stationary_period_on_each_mixed_component_whose_material_origin_set_is_nontrivial_and_proper
