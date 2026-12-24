import C30RSeatEndsTrueIntervalDegree
import C30RSeatEndsOneBranchMass
open Set Filter Function Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
/-- A screen has only one area measure with the original metric on the
charts. This lets the reference-inverse branch and the signed graph use
the very same Borel measure, including for negative or vanishing graph
Jacobian. Compact sphere coordinates and a finite atlas are not required. -/
theorem original_angular_riemannian_area_with_its_genuine_local_chart_densities_is_unique
    {C:Type*}[TopologicalSpace C][MeasurableSpace C][BorelSpace C]
    [Nonempty C][SecondCountableTopology C](A:ActualOriginalAngleMetricAtlas C)(ν μ:Measure C)
    (nv:∀p,ν.restrict (A.chart p).source=(A.localMeasure p).restrict (A.chart p).source)
    (mv:∀p,μ.restrict (A.chart p).source=(A.localMeasure p).restrict (A.chart p).source):ν=μ:=by
  classical
  let U:=fun p=>(A.chart p).source
  have op(p:C):IsOpen (U p):=(A.chart p).open_source
  have cover:univ⊆⋃p,U p:=fun p _=>mem_iUnion.mpr ⟨p,A.centered p⟩
  obtain ⟨s,hs⟩:=isLindelof_univ.indexed_countable_subcover U op cover
  ext V hv
  obtain ⟨K,hm,sub,dis,un⟩:=rayFlux_disjoint_borel_pieces V (U∘s) hv
    (fun n=>(op _).measurableSet) (fun p _=>hs (mem_univ p))
  rw [←un,measure_iUnion dis hm,measure_iUnion dis hm]
  apply tsum_congr
  intro n
  have eq:ν.restrict (U (s n))=μ.restrict (U (s n)):=(nv _).trans (mv _).symm
  have same:=congrArg (fun m:Measure C=>m (K n)) eq
  have within:K n⊆U (s n):=sub n
  have keep:K n ∩ U (s n)=K n:=Set.inter_eq_left.mpr within
  have v:ν (K n ∩ U (s n))=μ (K n ∩ U (s n)):=by simpa only [Measure.restrict_apply (hm n)] using same
  rw [keep] at v;exact v

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- The same native area gives mass one to each physical reference inverse
and unchanged signed mass to its actual stationary angular graph on the
true radial interval, with no derivative condition outside the collar. -/
theorem a_single_original_chart_inverse_and_its_actual_angle_shift_on_the_same_radial_interval_have_the_same_physically_normalized_mass
    (H:ClassificationInput (M:=M) (S:=S)){C:Type*}[MetricSpace C][MeasurableSpace C][BorelSpace C]
    [CompactSpace C][Nonempty C][SecondCountableTopology C](A:ActualOriginalAngleMetricAtlas C)
    (P:ℝ→C≃ₜC)(ν:Measure C)[IsFiniteMeasure ν]
    (area:∀p,ν.restrict (A.chart p).source=(A.localMeasure p).restrict (A.chart p).source)
    (pc:Continuous (fun z:ℝ×C=>P z.1 z.2))(idP:∀y,P 0 y=y)(law:∀s t y,P (s+t) y=P s (P t y))
    (iso:∀t,A.Isometry (P t))(a b:ℝ)(ab:a<b)(h v:ℝ×C→ℝ)
    (hc:ContinuousOn h {z|z.1∈Ioo a b})(vc:ContinuousOn v {z|z.1∈Ioo a b})
    (along:∀r∈Ioo a b,∀y:C,HasDerivAt (fun t=>h (r,P t y)) (v (r,y)) 0)
    (p:C)(pos:∀y∈(A.chart p).target,0<A.realDensity p y)
    (T:OpenPartialHomeomorph (ℝ×C) SpaceModel)
    (inside:∀x∈T.source,x.2∈(A.chart p).source ∧ x.1∈Ioo a b)
    (sm:ContDiffOn ℝ ∞ (fun z=>T ((originalEndTrueAngularProductRoom A p).symm z))
      (((originalEndTrueAngularProductRoom A p).symm.trans T).source))
    (f:SpaceModel→ℝ)(fc:Continuous f)(K:Set SpaceModel)(kc:IsCompact K)
    (kt:K⊆T.target)(off:∀z∉K,f z=0):
    let W:=fun z:ℝ×C=>(z.1,P (-h z) z.2)
    ∃g:ℝ×C→ℝ,Continuous g ∧ HasCompactSupport g ∧
      (∀x∉T.symm '' K,g x=0) ∧
      (∀x∈T.source,g x=|(fderiv ℝ (fun z=>T ((originalEndTrueAngularProductRoom A p).symm z))
        (originalEndTrueAngularProductRoom A p x)).det| * f (T x)/A.realDensity p (A.chart p x.2)) ∧
      ∫x,(1-v x)*g (W x) ∂(volume:Measure ℝ).prod ν=∫z,f z:=by
  intro W
  obtain ⟨μ,_,μr,tests⟩:=H.other_end_actual_the_signed_degree_of_the_original_angular_graph_on_a_true_truncated_end_preserves_each_compactly_supported_sheet_test_using_only_the_height_on_that_end A P pc idP law iso
  have eq:=original_angular_riemannian_area_with_its_genuine_local_chart_densities_is_unique A μ ν μr area
  subst μ
  obtain ⟨g,gc,gs,_,vals,_,off',mass⟩:=originalEnd_the_same_target_top_test_on_each_true_reference_sheet_has_exactly_its_own_mass_in_radial_measure_times_the_original_angular_area A ν area p pos T (fun x hx=>(inside x hx).1) sm f fc K kc kt off
  have compact:IsCompact (T.symm '' K):=kc.image_of_continuousOn (T.symm.continuousOn.mono kt)
  have within:T.symm '' K⊆{z:ℝ×C|z.1∈Ioo a b}:=by
    rintro _ ⟨z,hz,rfl⟩;exact (inside _ (T.map_target (kt hz))).2
  have charge:=(tests a b ab h v hc vc along (T.symm '' K) compact within g gc off').2.2.2.2
  exact ⟨g,gc,gs,off',vals,charge.trans mass⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.original_angular_riemannian_area_with_its_genuine_local_chart_densities_is_unique
#print axioms EMClassification.C30RSeatEnds.a_single_original_chart_inverse_and_its_actual_angle_shift_on_the_same_radial_interval_have_the_same_physically_normalized_mass