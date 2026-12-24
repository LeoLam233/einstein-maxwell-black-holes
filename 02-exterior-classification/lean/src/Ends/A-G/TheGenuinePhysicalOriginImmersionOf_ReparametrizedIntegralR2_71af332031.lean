import C30RSeatEndsOneActualOrdinaryR20EndOwnsItsFullSourceRecutTheOriginalFiniteConormalAndTheMovingIsometriesOfTheSamePhysicalAngularAreaR3
open Set Filter Function Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Here the immersion is the ACTUAL marked corner origin, which need not be
the position of the labelled point of the old section. -/
theorem the_actual_positive_compact_origin_screen_of_the_same_counted_material_component_pays_its_stationary_angle_area_and_signed_chart_mass
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
 [ChartedSpace (ℝ×ℝ) ↥c.val][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥c.val]
 (P:StationaryFlow ↥c.val)(q:↥c.val→M):
 let C:=c.val;let I:=𝓘(ℝ,ℝ×ℝ);let γ:=H.actualOrdinarySectionForm q
 ContMDiff I STModel ∞ q → (∀x (v:ℝ×ℝ),v≠0→0<γ x v v) →
 ContMDiff (RModel.prod I) I ∞ (fun z:ℝ×C=>P.eval z.1 z.2) →
 (∀s x,q (P.eval s x)=H.flow.eval s (q x)) → NativePureAngleAreaAndItsMovingJacobian H q P:=by
  classical
  intro C I γ qs positive ps phys
  letI:MeasurableSpace ↥C:=borel ↥C
  letI:BorelSpace ↥C:=⟨rfl⟩
  have geo(s:ℝ)(x:↥C)(v w:ℝ×ℝ):γ (P.eval s x) (mfderiv I I (P.eval s) x v) (mfderiv I I (P.eval s) x w)=γ x v w:=by
    have pS:ContMDiff I I ∞ (P.eval s):=ps.comp (contMDiff_const.prodMk contMDiff_id)
    have fs:ContMDiff STModel STModel ∞ (H.flow.eval s):=H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)
    have eq:q∘P.eval s=(H.flow.eval s)∘q:=funext (phys s)
    have dx(z:ℝ×ℝ):mfderiv I STModel q (P.eval s x) (mfderiv I I (P.eval s) x z)=H.framePush s (q x) (mfderiv I STModel q x z):=by
      have m:(mfderiv I STModel (q∘P.eval s) x z:SpaceTimeModel)=(mfderiv I STModel ((H.flow.eval s)∘q) x z:SpaceTimeModel):=congrArg (fun F:↥C→M=>(mfderiv I STModel F x (z:TangentSpace I x):SpaceTimeModel)) eq
      exact (mfderiv_comp_apply x ((qs _).mdifferentiableAt (by simp)) ((pS _).mdifferentiableAt (by simp)) (z:TangentSpace I x)).symm.trans (m.trans (mfderiv_comp_apply x ((fs _).mdifferentiableAt (by simp)) ((qs _).mdifferentiableAt (by simp)) (z:TangentSpace I x)))
    change H.g (q (P.eval s x)) _ _=_
    have loc:q (P.eval s x)=H.flow.eval s (q x):=phys s x
    calc
      _=H.g (q (P.eval s x)) (H.framePush s (q x) (mfderiv I STModel q x v)) (H.framePush s (q x) (mfderiv I STModel q x w)):=congrArg₂ (fun a b:SpaceTimeModel=>H.g (q (P.eval s x)) a b) (dx v) (dx w)
      _=H.g (H.flow.eval s (q x)) (H.framePush s (q x) (mfderiv I STModel q x v)) (H.framePush s (q x) (mfderiv I STModel q x w)):=congrArg (fun m:M=>H.g m (H.framePush s (q x) (mfderiv I STModel q x v)) (H.framePush s (q x) (mfderiv I STModel q x w))) loc
      _=_:=((H.metric_stationary s).2 _ _ _).symm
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
  have S(s:ℝ):ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,ℝ×ℝ) ∞ (P.eval s):=ps.comp (contMDiff_const.prodMk contMDiff_id)
  let φ:ℝ→C≃ₜC:=fun s=>
    { toFun:=P.eval s
      invFun:=P.eval (-s)
      left_inv:=by intro y;rw [←P.add,neg_add_cancel,P.zero]
      right_inv:=by intro y;rw [←P.add,add_neg_cancel,P.zero]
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
  refine ⟨A,ν,fin,area,?_,den,?_,?_,fun s=>⟨φ s,fun _=>rfl,iso s⟩,?_,?_⟩
  · rw [ch];exact met
  · rw [ch];exact sm
  · rw [ch];exact rev
  · exact fun s=>A.same_actual_label_area_measurePreserving ν area (φ s) (iso s)
  · intro a b ab h v hp vp along i T inside smooth f fc K kc kt off
    exact a_single_original_chart_inverse_and_its_actual_angle_shift_on_the_same_radial_interval_have_the_same_physically_normalized_mass H A φ ν area ps.continuous P.zero P.add iso a b ab h v hp vp along i (den i) T inside smooth f fc K kc kt off

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_positive_compact_origin_screen_of_the_same_counted_material_component_pays_its_stationary_angle_area_and_signed_chart_mass
