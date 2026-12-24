import TOD6_OTHER_END_ACTUAL_C30R_FORWARD_DEGREE_ONE_A_SINGLE_DISTANT_POSITIVE_TEST_GERM_PROPAGATES_THROUGH_ALL_TRUE_ORIENTED_CHARTS_OF_A_CONNECTED_ORBIT_SPACE_FOR_ARBITRARY_COMPACT_TOP_DENSITIES_R2
import TOD6_OTHER_END_ACTUAL_C30R_AN_ARBITRARY_SMOOTH_COMPACT_TOP_DENSITY_CAN_BE_TRANSLATED_IN_ANY_WRITTEN_ORBIT_CHART_OF_THE_ACTUAL_PROPER_SECTION_WITHOUT_CHANGING_ITS_TRUE_SIGNED_PULLBACK_EVEN_AT_CRITICAL_POINTS_R3
import TOD6_OTHER_END_ACTUAL_C30R_AN_ARBITRARY_COMPACT_TOP_FORM_HAS_ITS_OWN_TRUE_SMOOTH_ZERO_EXTENSION_AFTER_A_CHANGE_OF_ORBIT_CHART_PRESERVING_BOTH_THE_TARGET_INTEGRAL_AND_THE_POINTWISE_SIGNED_CURRENT_OF_THE_ORIGINAL_SECTION_R6
import TOD6_OTHER_END_ACTUAL_C30R_THE_SINGLE_TRUE_FAR_BRANCH_GIVES_DEGREE_ONE_FOR_EVERY_COMPACT_TEST_INSIDE_ITS_OWN_PARTIAL_QUOTIENT_CHART_WITHOUT_EXTENDING_THAT_CHART_OUTSIDE_THE_REMOTE_REGION_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4 Tod3.SpinClifford Tod3.RestHarmonic MeasureTheory Matrix
open scoped BigOperators

/-- The actual signed degree of a proper projection, propagated from its
native distant inverse branch to *every* chart of a connected orbit space.
The source may have critical points. All test densities in each returned
room are allowed; their integrability and their transport on overlaps are
derived for the actual source metric and its actual volume form. -/
theorem originalSection_the_proper_physical_projection_has_remote_normalized_local_signed_degree_one_in_every_true_quotient_chart
    {X Q:Type*}[TopologicalSpace X][MeasurableSpace X][BorelSpace X][T2Space X][Nonempty X]
    [SecondCountableTopology X][NormalSpace X][SigmaCompactSpace X][LocallyCompactSpace X]
    [ChartedSpace SpaceModel X][IsManifold CutModel ∞ X][TopologicalSpace Q][PreconnectedSpace Q]
    (A:ActualSpatialMetricAtlas X)(π:X→Q)(pp:IsProperMap π)(pc:Continuous π)
    (E:Set (OpenPartialHomeomorph Q SpaceModel))(cover:∀q:Q,∃e∈E,q∈e.source)
    (sg:∀p q x,x∈(A.chart p).source∩(A.chart q).source→0<(actualSpatialJacobian (A.transition p q) (A.chart p x)).det)
    (compat:∀φ:X→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (cd:∀e∈E,∀p:X,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting A ((e:Q→SpaceModel) ∘ π) p)
      (actualOriginalLocalProjectionChartDomain A (π ⁻¹' e.source) p))
    (changes:∀e∈E,∀d∈E,let T:=(e.symm.trans d)
      ContDiffOn ℝ ∞ T T.source∧∀x∈T.source,0<(actualSpatialJacobian T x).det)
    (far:∃(e:OpenPartialHomeomorph Q SpaceModel)(q:Q)(p:X)(U:Set SpaceModel),e∈E∧q∈e.source∧IsOpen U∧e q∈U∧U⊆e.target∧
      let M₀:=π ⁻¹' (e.source∩e ⁻¹' U)
      M₀⊆(A.chart p).source∧InjOn (e∘π) M₀∧U⊆(e∘π) '' M₀∧
        ∀z∈(A.chart p) '' M₀,0<(actualSpatialJacobian (actualOriginalProjectionWriting A (e∘π) p) z).det):
    ∀(q:Q)(e:OpenPartialHomeomorph Q SpaceModel),e∈E→q∈e.source→
      ∃O:Set SpaceModel,IsOpen O∧e q∈O∧O⊆e.target∧
        ∀(f:SpaceModel→ℝ)(K:Set SpaceModel),ContDiff ℝ ∞ f→IsCompact K→K⊆O→(∀z∉K,f z=0)→
        (∫x,actualOriginalProjectionLocalSignedScalar A π e f x ∂A.volume)=∫z,f z:=by
  classical
  let V:=fun (e:OpenPartialHomeomorph Q SpaceModel)(f:SpaceModel→ℝ)=>
    ∫x,actualOriginalProjectionLocalSignedScalar A π e f x ∂A.volume
  apply originalPhysicalTopDegree_one_true_remote_germ_reaches_every_chart_at_every_point_of_the_connected_original_quotient V E cover
  · intro e ea f a K fs kc off inside
    let K':=(fun z:SpaceModel=>z+a) '' K
    have sub:K⊆e.target:=by
      intro z zk
      apply inside
      exact ⟨(z,0),⟨zk,by norm_num⟩,by simp⟩
    have endsub:K'⊆e.target:=by
      rintro _ ⟨z,zk,rfl⟩
      apply inside
      exact ⟨(z,1),⟨zk,by norm_num⟩,by simp⟩
    have off'(z:SpaceModel)(kz:z∉K'):f (z-a)=0:=off _ (fun h=>kz ⟨z-a,h,sub_add_cancel _ _⟩)
    have If:=(originalSection_the_actual_local_signed_pullback_of_every_continuous_compact_top_density_in_a_true_quotient_chart_is_continuous_and_integrable_in_the_original_source_volume
        A π pp pc e (cd e ea) sg f fs.continuous K kc sub off).2.2
    have Ig:=(originalSection_the_actual_local_signed_pullback_of_every_continuous_compact_top_density_in_a_true_quotient_chart_is_continuous_and_integrable_in_the_original_source_volume
        A π pp pc e (cd e ea) sg (fun z=>f (z-a)) (fs.continuous.comp (continuous_id.sub continuous_const))
        K' (kc.image (continuous_id.add continuous_const)) endsub off').2.2
    exact originalSection_the_same_arbitrary_actual_local_top_test_and_its_translate_have_equal_signed_pullbacks_of_the_proper_physical_projection
      A π pp pc e (cd e ea) sg compat f fs a K kc off inside If Ig
  · intro e ea d da f K fs kc kt off
    let T:=e.symm.trans d
    have written(x:X)(xe:π x∈e.source)(_xd:π x∈d.source):
        DifferentiableAt ℝ (actualOriginalProjectionWriting A (e∘π) x) (A.chart x x):=by
      have hx:(A.chart x x)∈actualOriginalLocalProjectionChartDomain A (π ⁻¹' e.source) x:=
        ⟨(A.chart x).map_source (A.memSource x),by
          change π ((A.chart x).symm (A.chart x x))∈e.source
          rwa [(A.chart x).left_inv (A.memSource x)]⟩
      have op:=actualOriginalLocalProjectionChartDomain_open A (π ⁻¹' e.source) (e.open_source.preimage pc) x
      exact (((cd e ea x _ hx).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
    obtain ⟨g,L,eq,_,_,gs,goff,_,value,same⟩:=
      originalSection_arbitrary_compact_top_density_moves_across_two_true_orbit_charts_with_the_same_target_integral_and_the_same_pointwise_signed_source_scalar
        A π pc e d f fs K kc off kt (changes e ea d da).1 (changes e ea d da).2 written
    subst L
    exact ⟨g,gs,goff,value,congrArg (fun m:X→ℝ=>∫x,m x ∂A.volume) same⟩
  · obtain ⟨e,q,p,U,ea,qe,uo,qu,ut,small,inj,onto,pos⟩:=far
    refine ⟨q,e,ea,qe,U,uo,qu,ut,?_⟩
    exact originalSection_one_genuine_positive_far_branch_evaluates_every_compact_top_test_in_its_own_partial_orbit_chart
      A π pp pc e (cd e ea) sg p U uo ut small inj onto pos
end
end EMClassification
#print axioms EMClassification.originalSection_the_proper_physical_projection_has_remote_normalized_local_signed_degree_one_in_every_true_quotient_chart
