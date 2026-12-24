import C30RSeatEndsTheGluedPhysicalAngularMetricOfTheWholeRealMixedEdgeGivesOneInvariantAreaAndItsTrueSignedRecutIntegralWithoutAGlobalCutImmersionR3

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section

/-- Restriction is by the original inclusion (and not by an arbitrary
spherical parametrization). The area coefficients in these smaller
charts are literally those of the original atlas. -/
theorem restricting_the_original_physical_angular_atlas_to_an_open_label_part_preserves_its_exact_charts_gram_density_and_all_actual_preserving_isometries
    {X:Type*}[TopologicalSpace X] (A:ActualOriginalAngleMetricAtlas X)
    (C:Set X)(op:IsOpen C)[Nonempty C] :
    ∃ B:ActualOriginalAngleMetricAtlas C,
      (∀i:C,∀p:C,B.chart i p=A.chart i.val p.val) ∧
      (∀i:C,∀z,z∈(B.chart i).target→z∈(A.chart i.val).target ∧
          ((B.chart i).symm z).val=(A.chart i.val).symm z) ∧
      (∀i:C,B.metric i=A.metric i.val) ∧
      ∀(P:X≃ₜX)(Q:C≃ₜC),(∀x:C,(Q x).val=P x.val)→A.Isometry P→B.Isometry Q:=by
  classical
  let j:=op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:C→X)
  have val(x:C):j x=x.val:=congrFun (op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply _) x
  have src(x:C):x∈j.source:=by rw [op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source];exact mem_univ x
  let e:=fun p:C=>j.trans (A.chart p.val)
  have fw(p q:C):e p q=A.chart p.val q.val:=congrArg (A.chart p.val) (val q)
  have bk(p:C)(z:LabelPlane)(hz:z∈(e p).target):
      z∈(A.chart p.val).target ∧ ((e p).symm z).val=(A.chart p.val).symm z:=
    ⟨hz.1,(val ((e p).symm z)).symm.trans (j.right_inv hz.2)⟩
  have source(p x:C)(hx:x∈(e p).source):x.val∈(A.chart p.val).source:=(val x) ▸ hx.2
  have trans(p q:C)(z:LabelPlane)(hz:z∈(e p).target)(hx:(e p).symm z∈(e q).source):
      let t:=e q ∘ (e p).symm
      DifferentiableAt ℝ t z ∧ A.metric p.val z=(sphereTransitionMatrix (fderiv ℝ t z)).transpose*
        A.metric q.val (t z)*sphereTransitionMatrix (fderiv ℝ t z):=by
    intro t
    let t₀:=A.chart q.val ∘ (A.chart p.val).symm
    have eq:t=ᶠ[𝓝 z]t₀ :=by
      filter_upwards [(e p).open_target.mem_nhds hz] with b hb
      exact (fw q _).trans (congrArg (A.chart q.val) (bk p b hb).2)
    have h: (A.chart p.val).symm z∈(A.chart q.val).source :=(bk p z hz).2 ▸ source q _ hx
    have jet:=A.overlap p.val q.val z (bk p z hz).1 h
    exact ⟨jet.1.congr_of_eventuallyEq eq,by rw [eq.fderiv_eq (𝕜:=ℝ),eq.self_of_nhds];exact jet.2⟩
  let B:ActualOriginalAngleMetricAtlas C:={
    chart:=e,centered:=fun y=>⟨src y,(val y).symm ▸ A.centered y.val⟩,metric:=fun y=>A.metric y.val,
    densityContinuous:=fun p=>(A.densityContinuous p.val).mono (fun z hz=>(bk p z hz).1),overlap:=trans}
  refine ⟨B,fw,bk,fun _=>rfl,?_⟩
  intro P Q agrees isom p q z hz hx
  let t:=e q ∘ Q ∘ (e p).symm
  let t₀:=A.chart q.val ∘ P ∘ (A.chart p.val).symm
  have eq:t=ᶠ[𝓝 z]t₀:=by
    filter_upwards [(e p).open_target.mem_nhds hz] with b hb
    exact (fw q _).trans (congrArg (A.chart q.val) ((agrees _).trans (congrArg P (bk p b hb).2)))
  have h: P ((A.chart p.val).symm z)∈(A.chart q.val).source:=by
    have s:=source q _ hx
    rw [agrees,(bk p z hz).2] at s
    exact s
  have jet:=isom p.val q.val z (bk p z hz).1 h
  change DifferentiableAt ℝ t z ∧ A.metric p.val z=(sphereTransitionMatrix (fderiv ℝ t z)).transpose*
    A.metric q.val (t z)*sphereTransitionMatrix (fderiv ℝ t z)
  exact ⟨jet.1.congr_of_eventuallyEq eq,by rw [eq.fderiv_eq (𝕜:=ℝ),eq.self_of_nhds];exact jet.2⟩

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Simultaneously on all actual components of this ONE genuine R20
section: the restricted flow never changes the original separated mark,
its area is read off the very same positive physical material metric,
and its signed recut integral has the genuine source density. -/
theorem every_original_finite_edge_component_of_the_same_degree_section_has_the_restriction_of_one_material_angular_metric_and_its_own_signed_inverse_chart_integrals
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(x₀:edgeOf R.sectionSet):
    let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
    ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
      IsOpen U ∧ doubleEdgeOf R⊆U ∧ NativeMixedLabelDynamics R P k U b ∧
      ∃(L:E→NativeMixedMetricRoom H E)(F:RealAnglePlane≃L[ℝ]LabelPlane)(A:ActualOriginalAngleMetricAtlas E),
        (∀i,A.chart i=(L i).chart.trans F.toHomeomorph.toOpenPartialHomeomorph) ∧
        (∀i z,A.metric i z=spherePairMatrix (H.actualOrdinarySectionForm (L i).write (F.symm z)) F.symm.toContinuousLinearMap) ∧
        ∀c:edgeComponents R.sectionSet,
          let C:=c.val;letI :MeasurableSpace C:=borel C;letI :BorelSpace C:=⟨rfl⟩
          ∃(Q:ℝ→C≃ₜC)(B:ActualOriginalAngleMetricAtlas C)(μ:Measure C),
           (∀s (p:C),(Q s p).val=P s p.val) ∧ (∀i:C,∀p:C,B.chart i p=A.chart i.val p.val) ∧
           (∀i:C,B.metric i=A.metric i.val) ∧ IsFiniteMeasure μ ∧
           (∀i,μ.restrict (B.chart i).source=(B.localMeasure i).restrict (B.chart i).source) ∧
           (∀i z,z∈(B.chart i).target→0<B.realDensity i z) ∧
           (∀t,B.Isometry (Q t) ∧ MeasurePreserving (Q t) μ μ) ∧
           SamePhysicalReferenceChartCount (fun t x=>Q t x) B μ:=by
  classical
  intro E X
  letI :MeasurableSpace E:=borel E
  letI :BorelSpace E:=⟨rfl⟩
  obtain ⟨P,k,U,b,uo,double,dyn,L,ch,F,A,ν,charts,metric,_,_,pd,iso,_⟩:=
    the_actual_global_mixed_source_of_the_original_degree_section_owns_the_full_same_physical_angular_measure_and_its_signed_recut_law R x₀
  refine ⟨P,k,U,b,uo,double,dyn,L,F,A,charts,metric,?_⟩
  intro c C
  letI :MeasurableSpace C:=borel C
  letI :BorelSpace C:=⟨rfl⟩
  obtain ⟨x,hx⟩:=c.property
  have cc:connectedComponent x=C:=hx
  have geom:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x
  have copen:IsClopen C:=cc ▸ geom.1
  have co:IsOpen C:=copen.isOpen
  have cp:IsCompact C:=cc ▸ geom.2.1
  letI :CompactSpace C:=isCompact_iff_compactSpace.mp cp
  letI :Nonempty C:=⟨⟨x,cc ▸ mem_connectedComponent⟩⟩
  letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  letI :T2Space E:=inferInstanceAs (T2Space (edgeOf R.sectionSet))
  letI :T2Space C:=inferInstanceAs (T2Space ↥c.val)
  letI :CompactSpace E:=isCompact_iff_compactSpace.mp R.mixed.1
  letI :ChartedSpace RealAnglePlane E:=ch
  letI :SecondCountableTopology E:=ChartedSpace.secondCountable_of_sigmaCompact RealAnglePlane (M:=E)
  letI :SecondCountableTopology C:=inferInstanceAs (SecondCountableTopology ↥c.val)
  letI :MetricSpace C:=TopologicalSpace.metrizableSpaceMetric C
  have keep(s:ℝ)(y:C):P s y.val∈C:=by
    have path:Continuous (fun t:ℝ=>P t y.val):=dyn.motion.comp (continuous_id.prodMk continuous_const)
    have stay : range (fun t:ℝ=>P t y.val) ⊆ connectedComponent y.val := (isPreconnected_range path).subset_connectedComponent ⟨0,dyn.zero y.val⟩
    exact copen.connectedComponent_subset y.property (stay ⟨s,rfl⟩)
  let Q:ℝ→C≃ₜC:=fun s=>
    {toFun:=fun p=>⟨P s p.val,keep s p⟩,invFun:=fun p=>⟨P (-s) p.val,keep (-s) p⟩,
     left_inv:=fun p=>Subtype.ext (by change P (-s) (P s p.val)=p.val; rw [←dyn.add,neg_add_cancel,dyn.zero]),
     right_inv:=fun p=>Subtype.ext (by change P s (P (-s) p.val)=p.val; rw [←dyn.add,add_neg_cancel,dyn.zero]),
     continuous_toFun:=((dyn.motion.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _),
     continuous_invFun:=((dyn.motion.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _)}
  have cont:Continuous (fun z:ℝ×C=>Q z.1 z.2):=(dyn.motion.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have idQ(y:C):Q 0 y=y:=Subtype.ext (dyn.zero _)
  have addQ(s t:ℝ)(y:C):Q (s+t) y=Q s (Q t y):=Subtype.ext (dyn.add s t y.val)
  obtain ⟨B,fw,bk,gram,isoC⟩:=restricting_the_original_physical_angular_atlas_to_an_open_label_part_preserves_its_exact_charts_gram_density_and_all_actual_preserving_isometries A C co
  have positive(i:C)(z:LabelPlane)(hz:z∈(B.chart i).target):0<B.realDensity i z:=by
    change 0<Real.sqrt |(B.metric i z).det|
    rw [gram];exact pd i.val z (bk i z hz).1
  have Qi(t:ℝ):B.Isometry (Q t):=by
    obtain ⟨φ,same,isometric,_⟩:=iso t
    exact isoC φ (Q t) (fun y=>(same y.val).symm) isometric
  obtain ⟨μ,finite,area⟩:=B.same_actual_label_area_exists
  letI:IsFiniteMeasure μ:=finite
  refine ⟨Q,B,μ,fun _ _=>rfl,fw,gram,finite,area,positive,fun t=>⟨Qi t,B.same_actual_label_area_measurePreserving μ area (Q t) (Qi t)⟩,?_⟩
  intro a b ab h v hc vc slope i T inside smooth f fc K kc target off
  exact a_single_original_chart_inverse_and_its_actual_angle_shift_on_the_same_radial_interval_have_the_same_physically_normalized_mass H B Q μ area cont idQ addQ Qi a b ab h v hc vc slope i (positive i) T inside smooth f fc K kc target off
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_original_finite_edge_component_of_the_same_degree_section_has_the_restriction_of_one_material_angular_metric_and_its_own_signed_inverse_chart_integrals
