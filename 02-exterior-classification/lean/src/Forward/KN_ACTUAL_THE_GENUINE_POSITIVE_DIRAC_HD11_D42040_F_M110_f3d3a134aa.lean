import TOD2_FORWARD_KN_ACTUAL_ON_A_GENUINE_POSITIVE_ERNS_TAIL_OR_COMPACT_INTERIOR_ROOM_THE_FULL_PAIRED_ELECTRIC_SPATIAL_COMPONENTS_CURVATURE_AND_STAT_H6625130CFD_M108
import TOD2_FORWARD_KN_ACTUAL_THE_SAME_GENUINE_MARKED_ORBIT_CHART_OWNS_A_FULL_PHYSICAL_ELECTROVAC_SOURCE_BOX_AND_ITS_OWN_ZERO_SPIN_COST_ALONE_ANNIHILATES_THE_GLOBAL_INTRINSIC_GAP_AT_ITS_CENTER_M89
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6400000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_one_original_marked_spatial_chart_of_the_genuine_horizontal_section_pays_all_its_true_uncontracted_electric_curvature_and_stationary_shift_rows_at_its_own_center_from_the_two_actual_sections_alone
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (os:∀q,H.actualOrbitProjection (σo q)=q)
    (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (lapse:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (q:OrbitSpace H.flow H.outside) (θ:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let e:=C.chart q
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let pt:H'.outside:=⟨(σ q).val,reg.symm ▸ (σ q).property⟩
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let s:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
    let y:=actualAxisRepack.symm (0,e q)
    let f:=extChartAt STModel pt.val ∘ s
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let κ:=fun v=>(σ v).val
    let R:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ
    let Ω:MetricField M:=fun z=>(R z).1
    let B:MetricField M:=fun z=>(R z).2
    let b:((z:M)→TVec z→L[ℝ]ℝ):=fun z=>met z (α • H.T z)
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    0<o.sign pt.val (f y)*(actualChartJacobian f y).det →
    (∀i j,ContDiffAt ℝ ∞ (fun z=>restMassActualNativeSpatialSectionPull (κ∘e.symm) Ω z i j) (e q)) ∧
      (∀i j,ContDiffAt ℝ ∞ (fun z=>restMassActualNativeSpatialSectionPull (κ∘e.symm) B z i j) (e q)) ∧
      ∀i,ContDiffAt ℝ ∞ (fun z=>knActualOriginalSectionCovector C κ b q z i) (e q):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro e α H' reg pt o s y f met κ R Ω B b ss ec ei proper
  have gap(x:M) (hx:x∈H.outside):0<1+H.g x (α • H.T x) (α • H.T x):=by
    have tt:H.g x (α • H.T x) (α • H.T x)=α^2*H.g x (H.T x) (H.T x):=by
      simp only [map_smul,_root_.smul_apply,smul_eq_mul]
      ring
    rw [tt]
    simpa only [α,sub_neg_eq_add] using (kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC H D σo os n un lapse x hx).1
  obtain ⟨P,Pq,scope,pr,eqs,slots⟩:=kn_actual_a_genuine_given_marked_positive_orbit_chart_of_the_physical_section_keeps_all_its_coordinates_in_both_the_full_source_electrovac_equations_and_the_whole_transformed_metric H D σ sec q e (C.memSource q) θ ss ec ei proper gap
  have co:P.coordinates=f:=by funext z;change extChartAt STModel pt.val (P.read z).val=extChartAt STModel pt.val (s z);rw [pr]
  have pm:0<o.sign pt.val (P.coordinates (actualAxisRepack.symm (0,P.q)))*(actualChartJacobian P.coordinates (actualAxisRepack.symm (0,P.q))).det:=by rw [co,Pq];exact proper
  have marked:=(kn_actual_one_physical_orientation_sign_at_the_center_already_fixes_every_other_point_of_the_original_stationary_box_without_relabeling_a_single_spatial_or_clock_coordinate P o).1.mp pm
  let ι:=restTimeWrittenSlice 0
  let U:=originalU (knActualRawPhysicalMarkedErnst H D∘s)
  let E₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  let Φ:=fun z=>Complex.mk (Real.cos θ) (Real.sin θ)*P.originalPhi (fun x=>α*D.electric x) (fun x=>α*D.magnetic x) z
  let F:=actualRecoveryNativeOriginalComplexTensor s E₀ (actualOrientedDual D.orientation H.g E₀)
  let Hc:=P.originalCorrected (fun x=>α*D.electric x) (fun x=>α*D.magnetic x)
  let t:=Real.pi/2
  let w:=actualRecoveryNativeGaugeFromOldMetric P.metric (registeredAngleD U t)
  let C₀:=actualRecoveryPrescribedNativeSpatialCurvature w U Hc
  let Z:=registeredAngleSecond U Hc (fun _=>w) t
  let β:=fun z:E=>(writtenAngleQSecond (U z) t).im
  let E₁:=fun z:E=>fun i j:Ix3=>(Z z i.succ j.succ).im-(β z/2)*C₀ z i j
  let G:=registeredAngleMetric P.metric U (fun _=>w) t
  have src:=kn_actual_a_genuine_native_Ernst_room_with_its_original_positive_time_gap_pays_all_smooth_spatial_curvature_paired_electric_and_physical_stationary_covector_rows_including_ergoregion_points_before_any_spin_vanishes P.dom P.metric (knActualRawPhysicalMarkedErnst H D∘s) Φ F Hc eqs (fun z hz=>(slots z hz).1)
  have part:actualAxisRepack (ι (e q))=(0,e q):=by
    apply Prod.ext
    · exact (rest_time_written_slice_reads 0 (e q) (0:Ix3)).1
    · apply PiLp.ext;intro i;exact (rest_time_written_slice_reads 0 (e q) i).2
  have h₀:ι (e q)∈P.dom:=by
    have h:=(actual_affineTimeCell_geometry P.q P.radius P.radius_pos).2.2.1
    have dz:ι (e q)=actualAxisRepack.symm (0,P.q):=by apply actualAxisRepack.injective;rw [part,Pq,ContinuousLinearEquiv.apply_symm_apply]
    rw [dz];exact h
  have io:ContDiff ℝ ∞ ι:=contDiff_const.add restSpatialToSpaceTime.contDiff
  have op:IsOpen P.dom:=eqs.ernst.isOpen
  have near:∀ᶠ v in 𝓝 (e q),ι v∈P.dom:=io.continuous.continuousAt (op.mem_nhds h₀)
  have rows(v:SpaceModel) (hv:ι v∈P.dom):
      (∀i j,restMassActualNativeSpatialSectionPull (κ∘e.symm) Ω v i j=C₀ (ι v) i j) ∧
      (∀i j,restMassActualNativeSpatialSectionPull (κ∘e.symm) B v i j=E₁ (ι v) i j) ∧
      ∀i,knActualOriginalSectionCovector C κ b q v i=G (ι v) 0 i.succ:=by
    have tv:restActualGraphProjection (ι v)∈e.target:=scope hv
    have sc:=(kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label H D σ e (ι v) ss ei tv).1
    obtain ⟨cen,vec⟩:=kn_actual_on_the_original_zero_section_all_three_spatial_product_columns_are_the_derivatives_of_the_same_given_section_itself H D σ sec e v (sc.mdifferentiableAt (by simp))
    let ev(Q:MetricField M)(p:M)(u w:E):ℝ:=Q p u w
    let T₀:M→E:=fun p=>α • H.T p
    let col(i:Ix3):E:=mfderiv NativeSpaceModel STModel (κ∘e.symm) v (endUnitAxis i)
    let jac(i:Ix4):E:=mfderiv NativeSpaceTimeModel STModel s (ι v) (eAxis i)
    have ptEq:s (ι v)=(κ∘e.symm) v:=cen
    have je(i:Ix3):jac i.succ=col i:=vec i
    have rr(Q:MetricField M)(i j:Ix3):restMassActualNativeSpatialSectionPull (κ∘e.symm) Q v i j=restMassActualNativeSpacetimeTensorPull s Q (ι v) i.succ j.succ:=by
      change ev Q ((κ∘e.symm) v) (col i) (col j)=ev Q (s (ι v)) (jac i.succ) (jac j.succ)
      rw [je i,je j,ptEq]
    obtain ⟨cv,el⟩:=kn_actual_the_original_horizontal_projective_Maxwell_Gauss_book_gives_every_true_spatial_component_of_the_global_paired_electric_form_and_the_unintegrated_curvature_not_just_the_cyclic_Hodge_density_on_each_genuine_positive_source_room H D σo σ os n un lapse θ e (σ q) ss ei P pr marked (ι v) hv tv
    refine ⟨fun i j=>(rr Ω i j).trans (cv i j),fun i j=>(rr B i j).trans (el i j),?_⟩
    intro i
    have mat:=congrArg (fun L:FourMatrix=>L 0 i.succ) (slots (ι v) hv).2.2
    change ev met (s (ι v)) (jac 0) (jac i.succ)=G (ι v) 0 i.succ at mat
    have clk:jac 0=T₀ (s (ι v)):=(slots (ι v) hv).2.1
    rw [clk,je i,ptEq] at mat
    exact mat
  refine ⟨fun i j=>?_,fun i j=>?_,fun i=>?_⟩
  · apply (((src.1 i j).contDiffAt (op.mem_nhds h₀)).comp (e q) io.contDiffAt).congr_of_eventuallyEq
    filter_upwards [near] with v hv;exact (rows v hv).1 i j
  · apply (((src.2.1 i j).contDiffAt (op.mem_nhds h₀)).comp (e q) io.contDiffAt).congr_of_eventuallyEq
    filter_upwards [near] with v hv;exact (rows v hv).2.1 i j
  · apply (((src.2.2 i).contDiffAt (op.mem_nhds h₀)).comp (e q) io.contDiffAt).congr_of_eventuallyEq
    filter_upwards [near] with v hv;exact (rows v hv).2.2 i
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_original_marked_spatial_chart_of_the_genuine_horizontal_section_pays_all_its_true_uncontracted_electric_curvature_and_stationary_shift_rows_at_its_own_center_from_the_two_actual_sections_alone
