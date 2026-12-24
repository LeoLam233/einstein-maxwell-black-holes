import C30RSeatEndsFiniteRindlerCover
import C30RSeatEndsCornerGamma
import TOD6_OTHER_END_ACTUAL_C30R_THE_NATIVE_OPEN_SCREEN_HOMEOMORPHISM_OF_THE_ACTUAL_EDGE_HAS_THE_ORIGINAL_READER_AS_ITS_PARTIAL_COORDINATE_MAP_WITHOUT_CONVERTING_THE_TWO_REAL_ANGLES
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- All origins, including ones that do not lie on S₁, have a genuine
smooth angle reader in the physical spacetime. Its inverse writes the
original common lip and has a strictly positive physical screen metric.
The underlying space is the doubled, separated label surface. -/
theorem the_full_true_separated_bifurcation_surface_has_centered_smooth_physical_screen_rooms_with_the_actual_ambient_angle_reader_and_the_induced_positive_screen_metric
    (H:ClassificationInput (M:=M) (S:=S)):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun l:X=>l.val.point;let I:=𝓘(ℝ,ℝ×ℝ)
    ∀l:X,∃(e:OpenPartialHomeomorph X (ℝ×ℝ))(r:M→ℝ×ℝ),
      l∈e.source ∧ e l=0 ∧
      (∀x∈e.source,e x=r (q x) ∧ ContMDiffAt STModel I ∞ r (q x)) ∧
      ∀y∈e.target,let Q:=q∘e.symm
        ContMDiffAt I STModel ∞ Q y ∧
          ∀v:ℝ×ℝ,v≠0→0<H.g (Q y) (mfderiv I STModel Q y v) (mfderiv I STModel Q y v):=by
  classical
  intro X q I l
  obtain ⟨A,_⟩:=H.the_registered_original_double_axis_mark_and_the_open_separated_side_window_can_always_be_chosen_to_use_the_identical_original_physical_room_and_DOC_representative l.val l.property.1 l.property.2
  let Y:=OriginalCornerTransversePlane A.room.axis
  let K:=𝓘(ℝ,Y)
  let J:=A.room.actualAngularLipImmersion;let a:=A.room.actualDoubleAngle
  let F:Y≃L[ℝ]ℝ×ℝ:=ContinuousLinearEquiv.ofFinrankEq (by
    rw [show Module.finrank ℝ Y=2 from original_corner_true_transverse_plane_finrank A.room.axis A.room.unit_axis,Module.finrank_prod,Module.finrank_self])
  obtain ⟨O,N,oo,zo,no,ln,i,points,read⟩:=A.the_selected_corner_angle_is_a_homeomorphism_onto_a_relatively_open_neighborhood_of_the_entire_separated_double_stratum_not_only_an_injective_map_into_its_projected_physical_image l.val l.property
  obtain ⟨c,cs,ct,lc,ci,cr,cb⟩:=
    the_original_centered_angle_patch_and_its_existing_reader_have_one_open_partial_homeomorphism_in_the_unchanged_true_ordinary_angle_plane F.toHomeomorph O N oo no i ⟨l,ln⟩
  obtain ⟨J0,a0,js,as⟩:=A.room.the_true_common_lip_and_its_native_physical_angular_projection_are_smooth_reciprocal_readers_of_exactly_the_selected_double_stratum A.side A.sideRead
  have forward(x:X)(h:x∈c.source):c x=F (a (q x)):=by
    let v:N:=⟨x,cs ▸ h⟩
    exact (cr v).trans (congrArg F (read v))
  have cz:c l=0:=(forward l lc).trans (by rw [show a (q l)=0 from a0,F.map_zero])
  have raw(y:ℝ×ℝ)(h:y∈c.target):q (c.symm y)=J (F.symm y):=by
    have hh:y∈F '' O:=ct ▸ h
    obtain ⟨z,hz,rfl⟩:=hh
    let k:O:=⟨z,hz⟩
    change q (c.symm (F z))=J (F.symm (F z))
    rw [F.symm_apply_apply]
    exact (congrArg q (cb k)).trans (points k).1
  obtain ⟨radius,rpos,pos⟩:=A.room.the_same_native_screen_metric_read_from_the_genuine_corner_immersion_is_positive_definite_in_all_directions_on_one_full_open_ball_of_original_angles
  let Good:Set Y:={y|ContMDiffAt K STModel ∞ J y ∧ ContMDiffAt STModel K ∞ a (J y) ∧
      ∀v:Y,v≠0→0<H.g (J y) (mfderiv K STModel J y v) (mfderiv K STModel J y v)}
  have tj:Tendsto J (𝓝 0) (𝓝 (q l)):=by
    calc
      Filter.map J (𝓝 0) ≤ 𝓝 (J 0):=js.self_of_nhds.1.continuousAt.tendsto
      _ = 𝓝 (q l):=congrArg (fun m:M=>𝓝 m) J0
  have good:Good∈𝓝 0:=by
    filter_upwards [js,tj.eventually as,Metric.ball_mem_nhds (0:Y) rpos] with y jy ay my
    exact ⟨jy.1,ay.1,pos y my⟩
  obtain ⟨U,ug,uo,zu⟩:=_root_.mem_nhds_iff.mp good
  let V:Set (ℝ×ℝ):=F.symm ⁻¹' U
  have vo:IsOpen V:=uo.preimage F.symm.continuous
  let e:=(c.symm.restrOpen V vo).symm
  have ec:l∈e.source:=⟨lc,by change F.symm (c l)∈U;rw [cz,F.symm.map_zero];exact zu⟩
  let r:=F∘a
  have fs:ContMDiff K I ∞ F:=contMDiff_iff_contDiff.mpr F.contDiff
  have bs:ContMDiff I K ∞ F.symm:=contMDiff_iff_contDiff.mpr F.symm.contDiff
  refine ⟨e,r,ec,cz,?_,?_⟩
  · intro x hx
    have f:=forward x hx.1
    have ex:c.symm (c x)=x:=c.left_inv hx.1
    have op:=raw (c x) (c.map_source hx.1)
    rw [ex] at op
    exact ⟨f,(fs _).comp _ (op.symm ▸ (ug hx.2).2.1)⟩
  · intro y hy Q
    have hyc:y∈c.target:=hy.1
    have g:=ug hy.2
    have same:Q=ᶠ[𝓝 y] J∘F.symm:=(c.open_target.eventually_mem hyc).mono fun k h=>raw k h
    have sm:ContMDiffAt I STModel ∞ (J∘F.symm) y:=g.1.comp y (bs y)
    refine ⟨sm.congr_of_eventuallyEq same,?_⟩
    intro v nv
    have d:mfderiv I K F.symm y v=F.symm v:=by rw [mfderiv_eq_fderiv,F.symm.hasFDerivAt.fderiv];rfl
    have m:mfderiv I STModel Q y v=mfderiv K STModel J (F.symm y) (F.symm v):=by
      rw [same.mfderiv_eq]
      change (mfderiv I STModel (J∘F.symm) y) v=_
      exact (mfderiv_comp_apply y (g.1.mdifferentiableAt (by simp)) ((bs y).mdifferentiableAt (by simp)) (v : TangentSpace I y)).trans (congrArg (mfderiv K STModel J (F.symm y)) d)
    have base:Q y=J (F.symm y):=raw y hyc
    rw [m,base]
    exact g.2.2 (F.symm v) (fun h=>nv (F.symm.injective (h.trans F.symm.map_zero.symm)))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_full_true_separated_bifurcation_surface_has_centered_smooth_physical_screen_rooms_with_the_actual_ambient_angle_reader_and_the_induced_positive_screen_metric
