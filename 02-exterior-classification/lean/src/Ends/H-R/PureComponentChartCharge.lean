import C30RSeatEndsSingleSheetInducedMetric
import C30RSeatEndsPositiveOriginalAngularDensity
import C30RSeatEndsUniqueOriginalArea
import C30RSeatEndsIntrinsicAreaCoordinates
import Mathlib.Topology.Metrizable.Urysohn
open Set Filter Function Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
/-- All actual compact target-chart pullbacks on one open reference inverse:
each owns its own density, with signed weight 1 - Yh on the recut.
No auxiliary norm, area or reference sphere enters this interface. -/
def SamePhysicalReferenceChartCount {C:Type*}[TopologicalSpace C][MeasurableSpace C]
    (P:ℝ→C→C)(A:ActualOriginalAngleMetricAtlas C)(ν:Measure C):Prop:=
  ∀(a b:ℝ),a<b→∀h v:ℝ×C→ℝ,
    ContinuousOn h {z|z.1∈Ioo a b}→ContinuousOn v {z|z.1∈Ioo a b}→
    (∀r∈Ioo a b,∀y,HasDerivAt (fun t=>h (r,P t y)) (v (r,y)) 0)→
    ∀(p:C)(T:OpenPartialHomeomorph (ℝ×C) SpaceModel),
    (∀x∈T.source,x.2∈(A.chart p).source ∧ x.1∈Ioo a b)→
    ContDiffOn ℝ ∞ (fun z=>T ((originalEndTrueAngularProductRoom A p).symm z))
      (((originalEndTrueAngularProductRoom A p).symm.trans T).source)→
    ∀(f:SpaceModel→ℝ),Continuous f→∀(K:Set SpaceModel),IsCompact K→K⊆T.target→(∀z∉K,f z=0)→
    let W:=fun z:ℝ×C=>(z.1,P (-h z) z.2)
    ∃g:ℝ×C→ℝ,Continuous g ∧ HasCompactSupport g ∧
      (∀x∉T.symm '' K,g x=0) ∧
      (∀x∈T.source,g x=|(fderiv ℝ (fun z=>T ((originalEndTrueAngularProductRoom A p).symm z))
        (originalEndTrueAngularProductRoom A p x)).det| * f (T x)/A.realDensity p (A.chart p x.2)) ∧
      ∫x,(1-v x)*g (W x) ∂(volume:Measure ℝ).prod ν=∫z,f z
/-- From the *real* R20 S1, one pure component carries its physically
signed unit reference mass, with precisely the smooth angular action of
its whole positively normalized material clock and its actual spacetime
inverse-affine time. The existence/coverage of the projected reference
collars is separate from this local change-of-variables calculation. -/
theorem the_original_pure_component_of_the_actual_degree_one_section_pays_its_signed_reference_mass_on_its_own_time_angle_material_sheet
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(up:Bool)
    (ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)):
    let C:=c.val;let Q:=if up then H else H.horizonTimeReverse;let q:=fun x:C=>x.val.val.point
    letI :MeasurableSpace ↥C:=borel C;letI :BorelSpace ↥C:=⟨rfl⟩
    ∃(v:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(W:(p:M)→TVec p),
      H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) v ∧
      (∀x:edgeOf R.sectionSet,FutureTimelike Q.g Q.timeDirection x.val.point (W x.val.point)) ∧
      let L:=fun x:C=>(q x,horizonObserverNormalize (Q.g (q x)) (v x.val).2.2 (W (q x)))
      ∃(chart:ChartedSpace (ℝ×ℝ) C)(P:ℝ→C≃ₜC)(B:ℝ→C→ℝ×ℝ)(h:ℝ→ℝ)(T:ℝ×C→ℝ)
          (A:ActualOriginalAngleMetricAtlas C)(ν:Measure C),
        letI :ChartedSpace (ℝ×ℝ) C:=chart
        let I:=𝓘(ℝ,ℝ×ℝ);let K:=𝓘(ℝ,LabelPlane);let γ:=H.actualOrdinarySectionForm q
        let d:=fun s y=>B s (P (-s) y);let U:=regularPhysicalSheetTime (fun s y=>P s y) d h
        IsManifold I ∞ C ∧ ContMDiff I STModel ∞ q ∧
        (∀x,P 0 x=x) ∧ (∀s t x,P (s+t) x=P s (P t x)) ∧
        ContMDiff (RModel.prod I) I ∞ (fun w:ℝ×C=>P w.1 w.2) ∧
        (∀s y,ActualAffineRead H (L (P s y)) (H.stationaryPhase (orientedStationaryTime up s) (L y)) (B s y)) ∧
        ContMDiff (RModel.prod I) RModel ∞ T ∧
        (∀w,(T w,w.2)∈SweptAffineSet d ∧ U (T w,w.2)=w.1) ∧ (∀w∈SweptAffineSet d,T (U w,w.2)=w.1) ∧
        (∀y u,u≠0→0<γ y u u) ∧ IsFiniteMeasure ν ∧
        (∀i,ν.restrict (A.chart i).source=(A.localMeasure i).restrict (A.chart i).source) ∧
        (∀i y,A.metric i y=spherePairMatrix (E:=SpaceTimeModel) (H.g (q ((A.chart i).symm y))) (mfderiv K STModel (q∘(A.chart i).symm) y)) ∧
        (∀i y,y∈(A.chart i).target→0<A.realDensity i y) ∧
        (∀s,A.Isometry (P s) ∧ MeasurePreserving (P s) ν ν) ∧
        SamePhysicalReferenceChartCount (fun s y=>P s y) A ν:=by
  classical
  intro C Q q
  letI :MeasurableSpace ↥C:=borel C
  letI :BorelSpace ↥C:=⟨rfl⟩
  obtain ⟨v,W,mk,wt,cx,P,B,h,man,idP,grp,ps,positive,geo,qs,_,reads,_,_,_,_,_,_,_,_,_,E,_,_,ts,_,tr,rt⟩:=
    every_true_single_component_of_the_original_section_owns_its_whole_actual_immersed_null_sheet_with_its_metric_equal_to_the_original_positive_screen_and_its_entire_smooth_stationary_time R c up ord
  letI :ChartedSpace (ℝ×ℝ) ↥C:=cx
  letI :IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥C:=man
  letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨x,xc⟩:=c.property
  have comp:IsCompact C:=by change IsCompact c.val;rw [←xc];exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x).2.1
  letI :CompactSpace ↥C:=isCompact_iff_compactSpace.mp comp
  have cx0:connectedComponent x=C:=xc
  letI :Nonempty ↥C:=⟨⟨x,cx0 ▸ mem_connectedComponent⟩⟩
  letI :SecondCountableTopology ↥C:=ChartedSpace.secondCountable_of_sigmaCompact (ℝ×ℝ) (M:=↥C)
  letI :MetricSpace ↥C:=TopologicalSpace.metrizableSpaceMetric ↥C
  obtain ⟨e,ce,sm,rev⟩:=a_native_two_dimensional_angle_manifold_on_the_real_marked_component_comes_with_a_genuine_open_smooth_label_plane_cover C
  obtain ⟨A,ch,met,keep⟩:=a_genuine_smooth_physical_screen_with_its_native_local_angular_parameters_has_its_own_two_metric_area_atlas_and_every_angular_isometry_preserves_that_same_atlas H q qs e ce sm rev
  obtain ⟨ν,fin,area⟩:=A.same_actual_label_area_exists
  letI :IsFiniteMeasure ν:=fin
  have S(s:ℝ):ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,ℝ×ℝ) ∞ (P s):=ps.comp (contMDiff_const.prodMk contMDiff_id)
  let φ:ℝ→C≃ₜC:=fun s=>
    { toFun:=P s
      invFun:=P (-s)
      left_inv:=by intro y;rw [←grp,neg_add_cancel,idP]
      right_inv:=by intro y;rw [←grp,add_neg_cancel,idP]
      continuous_toFun:=(S s).continuous
      continuous_invFun:=(S (-s)).continuous }
  have iso(s:ℝ):A.Isometry (φ s):=keep (φ s) (S s) (geo s)
  have den(i:C)(z:LabelPlane)(hz:z∈(A.chart i).target):0<A.realDensity i z:=by
    rw [ch] at hz
    let x:↥C:=(e i).symm z
    have es:= (sm i).contMDiffAt ((e i).open_source.mem_nhds ((e i).map_target hz))
    have rs:=(rev i).contMDiffAt ((e i).open_target.mem_nhds hz)
    have price:=the_original_positive_screen_pays_strict_determinant_and_full_two_metric_density_in_each_of_its_genuine_working_angular_charts H q (e i) z hz qs.contMDiffAt es rs (positive x)
    change 0<Real.sqrt |(A.metric i z).det|
    rw [met];exact price.2
  refine ⟨v,W,mk,wt,cx,φ,B,h,_,A,ν,man,qs,idP,grp,ps,fun s y=>(reads s y).1,ts,fun w=>tr w.1 w.2,rt,positive,fin,area,?_,den,?_,?_⟩
  · rw [ch];exact met
  · exact fun s=>⟨iso s,A.same_actual_label_area_measurePreserving ν area (φ s) (iso s)⟩
  · intro a b ab h v hp vp along i T inside smooth f fc K kc kt off
    exact a_single_original_chart_inverse_and_its_actual_angle_shift_on_the_same_radial_interval_have_the_same_physically_normalized_mass H A φ ν area ps.continuous idP grp iso a b ab h v hp vp along i (den i) T inside smooth f fc K kc kt off
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_pure_component_of_the_actual_degree_one_section_pays_its_signed_reference_mass_on_its_own_time_angle_material_sheet