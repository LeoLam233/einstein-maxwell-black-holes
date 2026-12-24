import C30RSeatEndsThePositiveReceivingOrientationOfTheGenuineStationaryProductAtItsRegisteredZeroSliceIsTheSameAtEveryPhysicalClockAndInEveryOriginalAmbientChartR3
import TOD6_OTHER_END_ACTUAL_C30R_THE_ONE_SECTION_FROM_THE_ORIGINAL_MARKED_CUT_CARRIES_ALL_COORIENTED_SMOOTH_INTERIOR_GERMS_ITS_OWN_PROPER_PROJECTION_AND_ONE_TRUE_POSITIVE_REMOTE_BRANCH_WITH_ITS_ENTIRE_MIXED_FINITE_EDGE_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_PROPER_PHYSICAL_SECTION_PROJECTION_HAS_ACTUAL_LOCAL_SIGNED_DEGREE_ONE_IN_EVERY_ORIGINAL_ORBIT_ROOM_FROM_JUST_ITS_GENUINE_SINGLE_POSITIVE_FAR_BRANCH_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_SAME_COORIENTED_PHYSICAL_SECTION_IN_THE_ORIGINAL_EXTERIOR_HAS_A_TRUE_POSITIVELY_ORIENTED_IMMERSED_METRIC_ATLAS_WITH_ITS_OWN_SOURCE_VOLUME_R8
import TOD6_OTHER_END_ACTUAL_C30R_THE_GIVEN_ORIGINAL_SPACETIME_EVENT_CAN_BE_TAKEN_AS_ZERO_TIME_OF_THE_PHYSICAL_ORBIT_ATLAS_AND_THE_SAME_ORIENTATION_CAN_BE_READ_IN_POSITIVE_WINDOWS_OF_EVERY_TRUE_RECEIVING_CHART_R3
import TOD6_OTHER_END_ACTUAL_C30R_THE_SINGLE_ACTUAL_FUTURE_TIMELIKE_EVENT_OF_THE_GIVEN_SMOOTH_SECTION_CALIBRATES_THE_ORIGINAL_SOURCE_AND_QUOTIENT_SIGNS_WITHIN_THE_SAME_PHYSICAL_SPACETIME_CHART_R3
import TOD6_OTHER_END_ACTUAL_C30R_ONE_POSITIVELY_CALIBRATED_POINT_ON_THE_WHOLE_GENUINE_SINGLE_REMOTE_SHEET_PAYS_ALL_THE_FAR_BRANCH_HYPOTHESES_FOR_COMPACT_ORIENTED_TESTS_IN_AN_ACTUAL_PARTIAL_RECEIVING_CHART_R2
import DOC_ACTUAL_SIMPLY_CONNECTED_R2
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

open Tod4 Tod3.RestHarmonic Tod3.SpinClifford MeasureTheory
open scoped Matrix BigOperators

/-- The original signed integral and its chart data are produced together.
In particular the product and its inverse remain smooth in the original
quotient atlas, and the receiving orientation is read on the actual
stationary slice through *each* material reference event, not at a
second, tacitly substituted physical point. The intermediate source
atlas and four-dimensional observer are the very ones used for Stokes. -/
theorem OriginalC30RSignedDegreeSection.the_same_signed_degree_one_on_the_true_original_section_retains_the_full_smooth_stationary_product_and_the_actual_cooriented_source_and_receiving_four_frames_at_all_reference_events
    [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H):
    let G:=R.sectionSet;let Q:=OrbitSpace H.flow H.outside
    let π:=fun v:G=>H.actualOrbitProjection v.val
    letI : Nonempty G := ⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
    letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    ∃(B B':ActualSpatialMetricAtlas G)(ε:G→ℝ)(E:Set (OpenPartialHomeomorph Q SpaceModel)),
      (∀p,ε p*ε p=1) ∧ (∀p,B.metric p=restMassActualNativeSpatialSectionPull ((fun v:G=>v.val.val)∘(B.chart p).symm) H.g) ∧
      (∀p y,B'.metric p y=B.metric p (ε p • y)) ∧ (∀p y,(B'.chart p).symm y=(B.chart p).symm (ε p • y)) ∧
      (∀p q v,v∈(B'.chart p).source∩(B'.chart q).source→0<(actualSpatialJacobian (B'.transition p q) (B'.chart p v)).det)∧
      (∃(o:ActualOrientationOn H.outside)(s:(ℝ×Q)≃H.actualOutsideOpen)
          (P:RestActualSpatialSectionCoordinates B (fun v:G=>v.val.val) H.outside),
        ContMDiff (RModel.prod CutModel) STModel ∞ s ∧ ContMDiff STModel (RModel.prod CutModel) ∞ s.symm ∧
        (∀p,(B'.chart p).source⊆(B.chart p).source)∧(∀p x,B'.chart p x=ε p • B.chart p x)∧
        (∃A:∀p:G,ActualOriginalSectionPhysicalChartData G p,
           (∀p,B.chart p=(A p).chart) ∧ (∀p,P.anchor p=(A p).ambient) ∧
           letI : ChartedSpace SpaceModel G:=ActualOriginalSectionPhysicalChartData.nativeManifoldAtlas A
           IsManifold CutModel ∞ G ∧ ContMDiff CutModel STModel ∞ (fun v:G=>v.val.val) ∧
           ContMDiff CutModel CutModel ∞ π ∧
           (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (B.chart p).symm (B.chart p).target) ∧
           (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (B'.chart p).symm (B'.chart p).target)) ∧
        (∀c∈E,ContMDiffOn CutModel NativeSpaceModel ∞ c c.source ∧
          ContMDiffOn NativeSpaceModel CutModel ∞ c.symm c.target) ∧
        (∀c∈E,∀u∈(c:OpenPartialHomeomorph Q SpaceModel).target,∀t:ℝ,∀a:M,
           let w := fun x:SpaceModel=>(s (t,c.symm x)).val
           w u∈(extChartAt STModel a).source →
             0<o.sign a (extChartAt STModel a (w u))*(restMassActualNativeSectionAmbientFrame H w a u).det) ∧
        (∀t q,H.actualOrbitProjection (s (t,q))=q)∧
        (∀t q,(s (t,q)).val=H.flow.eval t (s (0,q)).val)∧
        (∀p,ε p=P.futurePhysicalSign o p (B.chart p p))∧
        (∀p y,y∈(B.chart p).target→(P.futureFrameAt p y).det≠0)∧
        (∀e∈E,∀y∈(e:OpenPartialHomeomorph Q SpaceModel).target,
          restMassActualNativeSectionPointSign H o ((fun q:Q=>(s (0,q)).val)∘e.symm) y=1)∧
        ∀e∈E,∀p,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting B' (e∘π) p)
          (actualOriginalLocalProjectionChartDomain B' (π ⁻¹' e.source) p))∧
      (∀q:Q,∃e∈E,q∈e.source)∧
      (∀c∈E,∀e∈E,let F:=c.symm.trans e
        ContDiffOn ℝ ∞ F F.source∧∀x∈F.source,0<(actualSpatialJacobian F x).det)∧
      ∀q:Q,∀e∈E,q∈(e:OpenPartialHomeomorph Q SpaceModel).source→
        ∃O:Set SpaceModel,IsOpen O ∧ e q∈O ∧ O⊆e.target ∧
          ∀(f:SpaceModel→ℝ)(K:Set SpaceModel),ContDiff ℝ ∞ f→IsCompact K→K⊆O→(∀z∉K,f z=0)→
            (∫v,actualOriginalProjectionLocalSignedScalar B' π e f v ∂B'.volume)=∫z,f z:=by
  classical
  intro G Q π
  let _ : Nonempty G := ⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
  let _ : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  let T₀:Set H.FarLabel:={y|R.R<‖y.val‖}
  let V:=H.actualTailQuotient '' T₀
  obtain ⟨vo,vn,_,T,pr,_,pos⟩:=R.remote
  obtain ⟨q₀,qv⟩:=vn
  let w:π ⁻¹' V:=T.symm ⟨q₀,qv⟩
  let p:G:=w.val
  let q:=π p
  have wv:q∈V:=w.property
  let _ : Nonempty G:=⟨p⟩
  obtain ⟨D⟩:=rest_mass_actual_original_input_has_one_physical_ADM_twist_and_product H 0
  obtain ⟨s,smoothS,smoothI,own,flow,anchor,tar⟩:=
    H.any_given_original_DOC_point_is_the_actual_zero_of_one_global_stationary_product_with_the_true_future_translation_and_positive_oriented_receiving_chart_cover D p.val
  obtain ⟨E,goods,_,cover,changes⟩:=tar
  obtain ⟨A,B,B',P,chart,metric,rank,subSrc,fwd,bwd,met,law,ach,sq,gm⟩:=
    H.actualSection_the_native_cooriented_original_section_owns_a_true_positive_spatial_atlas_and_its_chart_signs_are_the_ones_of_the_original_spacetime_future_observer
      G D.orientation (fun z=>R.interior z.val z.property)
  let _ : ChartedSpace SpaceModel G:=ActualOriginalSectionPhysicalChartData.nativeManifoldAtlas A
  let _ : IsManifold CutModel ∞ G:=gm.1
  let _ : LocallyCompactSpace G:=ChartedSpace.locallyCompactSpace (H:=SpaceModel) (M:=G)
  let _ : SigmaCompactSpace G:=inferInstance
  let _ : NormalSpace G:=inferInstance
  let _ : SimplyConnectedSpace H.outside:=H.actualOutside_simplyConnected
  have connected:IsPreconnected (univ:Set Q):=by
    let β:H.outside→Q:=H.actualOrbitProjection
    have sur:Surjective β:=H.actualOutsideOrbitOpenProjection.surjective
    have cont:Continuous β:=H.actualOutsideOrbitOpenProjection.continuous
    have uv:β '' (univ:Set H.outside)=univ:=image_univ.trans (range_eq_univ.mpr sur)
    exact uv ▸ isPreconnected_univ.image β cont.continuousOn
  let _ : PreconnectedSpace Q:=⟨connected⟩
  let ε:=fun v:G=>P.futurePhysicalSign D.orientation v (B.chart v v)
  let N := H.actualOutsideOpen
  let ι : G → N := fun v=>v.val
  have inc : ContMDiff CutModel STModel ∞ ι :=
    (ContMDiff.subtypeVal_comp_iff N ι).mp gm.2.1
  have ps:ContMDiff CutModel CutModel ∞ π:=gm.2.2.1
  have bi:=gm.2.2.2.1
  have gi:=gm.2.2.2.2
  have compat:∀φ:G→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ→ restActualSpatialWrittenSmooth B' φ:=by
    intro φ sm v
    exact contMDiffOn_iff_contDiffOn.mp (sm.comp_contMDiffOn (gi v))
  have cd (e:OpenPartialHomeomorph Q SpaceModel)(he:e∈E)(v:G):
      ContDiffOn ℝ ∞ (actualOriginalProjectionWriting B' (e∘π) v) (actualOriginalLocalProjectionChartDomain B' (π ⁻¹' e.source) v):=by
    intro y hy
    let u:=(B'.chart v).symm y
    have es:ContMDiffAt CutModel NativeSpaceModel ∞ e (π u):=
      ((goods e).mp he).1.1.contMDiffAt (e.open_source.mem_nhds hy.2)
    have cs:ContMDiffAt NativeSpaceModel CutModel ∞ (B'.chart v).symm y:=
      (gi v).contMDiffAt ((B'.chart v).open_target.mem_nhds hy.1)
    exact (contMDiffAt_iff_contDiffAt.mp (es.comp y (ps.contMDiffAt.comp y cs))).contDiffWithinAt
  obtain ⟨e,he,pe⟩:=cover q
  have good:=(goods e).mp he
  let c:=B.chart p
  let c':=B'.chart p
  let x:=c p
  let x':=c' p
  let m:=P.anchor p
  let b:=extChartAt STModel m
  let χ : SpaceModel → N := fun y=>(c.symm y).val
  let j:=fun y:SpaceModel=>(χ y).val
  have stored:c.symm x=p:=c.left_inv (B.memSource p)
  have storedPoint:j x=p.val.val:=congrArg (fun v:G=>v.val.val) stored
  have css:ContMDiffAt NativeSpaceModel CutModel ∞ c.symm x:=
    (bi p).contMDiffAt (c.open_target.mem_nhds (c.map_source (B.memSource p)))
  have χs:ContMDiffAt NativeSpaceModel STModel ∞ χ x:=inc.contMDiffAt.comp x css
  have eqA:c=(A p).chart:=chart p
  have inb:j x∈b.source:=P.ambient p (c.symm x) (c.map_target (c.map_source (B.memSource p)))
  have inj:Injective (fderiv ℝ (b∘j) x):=by
    have cx:x∈(A p).chart.target:=eqA ▸ c.map_source (B.memSource p)
    have same:b∘j=ᶠ[𝓝 x] b∘(A p).writer:=by
      filter_upwards [c.open_target.eventually_mem (c.map_source (B.memSource p))] with y hy
      have a:=(A p).writeSmooth y (eqA ▸ hy)
      change b (c.symm y).val.val=b ((A p).writer y)
      rw [eqA]
      exact congrArg b a.1
    rw [same.fderiv_eq]
    change Injective (fderiv ℝ ((extChartAt STModel (P.anchor p))∘(A p).writer) x)
    rw [ach]
    exact ((A p).writeSmooth x cx).2.2.2.1
  let t:=fun v:H.actualOutsideOpen=>(s.symm v).1
  have ts:ContMDiff STModel RModel ∞ t:=contMDiff_fst.comp smoothI
  have split(v:H.actualOutsideOpen):s.symm v=(t v,H.actualOrbitProjection v):=by
    refine Prod.ext ?_ ?_
    · rfl
    have h:=own (s.symm v).1 (s.symm v).2
    change H.actualOrbitProjection (s (s.symm v))=(s.symm v).2 at h
    rw [s.apply_symm_apply] at h
    exact h.symm
  have xχ:χ x=p.val:=congrArg (fun v:G=>v.val) stored
  have zt:t (χ x)=0:=by
    rw [xχ,←anchor]
    exact congrArg Prod.fst (s.symm_apply_apply (0,q))
  have qx:H.actualOrbitProjection (χ x)=q:=congrArg H.actualOrbitProjection xχ
  have ex:H.actualOrbitProjection (χ x)∈e.source:=qx.symm ▸ pe
  have es:ContMDiffAt CutModel NativeSpaceModel ∞ e (H.actualOrbitProjection (χ x)):=good.1.1.contMDiffAt (e.open_source.mem_nhds ex)
  have ei:ContMDiffAt NativeSpaceModel CutModel ∞ e.symm (e (H.actualOrbitProjection (χ x))):=good.1.2.contMDiffAt (e.open_target.mem_nhds (e.map_source ex))
  have tt:FutureTimelike H.g H.timeDirection (j x) (H.T (j x)):=storedPoint.symm ▸ (pos w).1
  have paid:=H.the_real_future_timelike_far_event_of_the_given_cooriented_section_calibrates_its_genuine_spatial_projection_jacobian_against_the_actual_original_oriented_stationary_product
      G D.orientation c x (c.map_source (B.memSource p)) (R.interior _ (c.symm x).property) m inb χs inj tt
      t s.symm ts smoothS split flow zt e ex es ei (good.2 _ (e.map_source ex))
  let f:=actualOriginalProjectionWriting B (e∘π) p
  let f':=actualOriginalProjectionWriting B' (e∘π) p
  let L:SpaceModel→L[ℝ]SpaceModel:=ε p • ContinuousLinearMap.id ℝ SpaceModel
  have unfoldSign:0<ε p*(actualSpatialJacobian f x).det:=paid
  have twice(a:SpaceModel):ε p • (ε p • a)=a:=by rw [smul_smul,sq,one_smul]
  have refl:L x'=x:=by
    change ε p • (B'.chart p p)=x
    rw [fwd]
    exact twice x
  have lawF : f' = f ∘ L:=by
    funext y
    change e (π ((B'.chart p).symm y))=e (π ((B.chart p).symm (L y)))
    rw [bwd]
    rfl
  have oldsm:ContDiffAt ℝ ∞ f x:=by
    change ContDiffAt ℝ ∞ (e ∘ (π ∘ c.symm)) x
    exact contMDiffAt_iff_contDiffAt.mp (es.comp x (ps.contMDiffAt.comp x css))
  have newSmooth:ContDiffAt ℝ ∞ f' x':=by
    rw [lawF]
    exact (show ContDiffAt ℝ ∞ f (L x') from refl.symm ▸ oldsm).comp x' L.contDiff.contDiffAt
  have df:HasFDerivAt f (fderiv ℝ f x) (L x'):=refl.symm ▸ (oldsm.differentiableAt (by simp)).hasFDerivAt
  have jet:HasFDerivAt f' ((fderiv ℝ f x).comp L) x':=lawF.symm ▸ df.comp x' L.hasFDerivAt
  have mat:actualSpatialJacobian f' x'=ε p • actualSpatialJacobian f x:=by
    ext i k
    change actualSpatialTransferMatrix _ i k=(ε p • actualSpatialJacobian f x) i k
    rw [actual_spatial_transfer_axis,jet.fderiv,Matrix.smul_apply]
    change fderiv ℝ f x (ε p • endUnitAxis k) i=ε p*(actualSpatialJacobian f x) i k
    rw [map_smul,actualSpatialJacobian,actual_spatial_transfer_axis]
    rfl
  have detnew:(actualSpatialJacobian f' x').det=ε p*(actualSpatialJacobian f x).det:=by
    rw [mat,Matrix.det_smul,Fintype.card_fin,show ε p^3=ε p from by calc
      _=(ε p*ε p)*ε p:=by ring
      _=ε p:=by rw [sq,one_mul]]
  have positive:0<(actualSpatialJacobian f' x').det:=detnew.symm ▸ unfoldSign
  obtain ⟨U,op,start,sub,properties⟩:=
    originalSection_a_single_calibrated_point_of_the_whole_genuine_remote_branch_produces_a_positive_test_window_with_no_additional_sheet
      B' π V vo T pr p wv e pe (B'.memSource p) newSmooth positive
  exact ⟨B,B',ε,E,sq,metric,met,bwd,law,
    ⟨D.orientation,s,P,smoothS,smoothI,subSrc,fwd,⟨A,chart,ach,gm⟩,
        (fun c hc=>((goods c).mp hc).1),
        (fun c hc u hu t a ha=>C30RSeatEnds.the_positive_receiving_volume_of_the_same_original_orbit_chart_is_read_at_every_actual_stationary_product_clock_including_the_zero_of_any_distinct_physical_reference
          H D.orientation s smoothS smoothI flow c ((goods c).mp hc).1.1 ((goods c).mp hc).1.2
          u hu t a ha (((goods c).mp hc).2 u hu)),
        own,flow,(fun _=>rfl),rank,(fun e he=>((goods e).mp he).2),cd⟩,cover,changes,
    originalSection_the_proper_physical_projection_has_remote_normalized_local_signed_degree_one_in_every_true_quotient_chart
      B' π R.proper ps.continuous E cover law compat cd changes ⟨e,q,p,U,he,pe,op,start,sub,properties⟩⟩
end
end EMClassification
#print axioms EMClassification.OriginalC30RSignedDegreeSection.the_same_signed_degree_one_on_the_true_original_section_retains_the_full_smooth_stationary_product_and_the_actual_cooriented_source_and_receiving_four_frames_at_all_reference_events
