import C30RSeatEndsEveryOrdinaryLabelNearAGenuineMixedCornerOwnsItsSmoothActualCutParameterAndBothPhysicalMetricReadingsR2
open Set Function Filter Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem edge_signed_closed_germ {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H)(u:edgeOf R.sectionSet)(b:Bool)
    (h:u.val.point∈(if b then H.Hplus else H.Hminus)):
    ∀ᶠ x:edgeOf R.sectionSet in 𝓝 u,x.val.point∈(if b then H.HplusClosed else H.HminusClosed):=by
  obtain ⟨k,mk,_⟩:=the_same_actual_finite_edge_has_one_signed_phase_family_with_no_ordinary_positive_return_and_real_double_feet R
  have germ:=mk.an_ordinary_point_has_a_whole_relative_neighborhood_with_one_physical_sign_and_the_correct_intrinsic_future_generator_for_that_orientation
    (the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons R) u b h
  cases b
  · filter_upwards [germ] with x hx
    exact H.horizonTimeReverse_future_horizon ▸ hx.2.1.1
  · exact germ.mono (fun _ a=>a.2.1.1)

/-- This is the change of charts on the actual cut, not merely the metric of
one of its two projected graphs. The given homeomorphism j carries an edge
label to its real common-ray origin. The local smooth isometric change T
actually reads that SAME j on the ordinary coordinate neighborhood. -/
def ChangesToTheSamePhysicalCornerOrigin {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H)(l:edgeOf R.sectionSet)(A:H.ActualDoubleAxisMark l.val)
    (U:Set (edgeOf R.sectionSet))(V:Set H.originalPhysicalSeparatedDoubleSurface)(j:U≃ₜV)
    (b:Bool)(F:A.room.ActualPhysicalFootChart b A.side)(u:U):Prop:=
  let Y:=ℝ×ℝ;let I:=𝓘(ℝ,Y);let K:=OriginalCornerTransversePlane A.room.axis
  ∃ (W:Set Y)(N:Set (edgeOf R.sectionSet))(i:W≃ₜN)(z:W)(w:Y→M)(T:OpenPartialHomeomorph Y K),
    IsOpen W ∧ IsOpen N ∧ z.val=0 ∧ (i z).val=u.val ∧
    w 0=u.val.val.point ∧ ContMDiffAt I STModel ∞ w 0 ∧
    (∀ᶠ y:W in 𝓝 z,w y.val=(i y).val.val.point) ∧
    0∈T.source ∧ T 0∈T.target ∧ T.symm (T 0)=0 ∧ ContDiffAt ℝ ∞ T 0 ∧ ContDiffAt ℝ ∞ T.symm (T 0) ∧
    (∀v:Y,T v=(F.read (w v)).1) ∧
    (∀v v':Y,A.room.actualAngularLipMetric (T 0) (fderiv ℝ T 0 v) (fderiv ℝ T 0 v')=v.1*v'.1+v.2*v'.2) ∧
    ∀ᶠ y:W in 𝓝 z,(i y).val∈U ∧ ∀a:U,a.val=(i y).val→
      T y.val=A.room.actualDoubleAngle (j a).val.val.point

theorem the_ordinary_transition_to_this_supplied_genuine_corner_origin_patch_is_the_actual_label_transition {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H)(l:edgeOf R.sectionSet)(A:H.ActualDoubleAxisMark l.val)
    (both:l.val.point∈H.HplusClosed∩H.HminusClosed)
    (U:Set (edgeOf R.sectionSet))(V:Set H.originalPhysicalSeparatedDoubleSurface)(oU:IsOpen U)(j:U≃ₜV)
    (a₀:U)(center:a₀.val=l)(b:Bool)(F:A.room.ActualPhysicalFootChart b A.side)
    (angle:∀a:U,a.val.val.point∈(if b then H.HplusClosed else H.HminusClosed)→
       A.room.actualDoubleAngle (j a).val.val.point=(F.read a.val.val.point).1):
    ∀ᶠ u:U in 𝓝 a₀,u.val.val.point∈(if b then H.Hplus else H.Hminus)→
      ChangesToTheSamePhysicalCornerOrigin R l A U V j b F u:=by
  let Y:=ℝ×ℝ
  have elt:Tendsto (Subtype.val:U→edgeOf R.sectionSet) (𝓝 a₀) (𝓝 l):=center ▸ continuous_subtype_val.tendsto a₀
  have near:=near_a_true_double_mark_each_ordinary_centre_has_an_actual_original_section_writer_whose_transition_into_any_registered_corner_foot_is_invertible_and_isometric R l A both b F
  filter_upwards [elt.eventually near] with u pay
  intro ordinary
  obtain ⟨W,N,i,z,w,wo,no,zz,iu,wz,ws,agree,sm,met,_,T,st,tg,Tread,back,inv⟩:=pay ordinary
  let α:=fun y:Y=>(F.read (w y)).1
  have eq:(T:Y→OriginalCornerTransversePlane A.room.axis)=α:=funext Tread
  have ctr:Tendsto (fun y:W=>(i y).val) (𝓝 z) (𝓝 u.val):=iu ▸ (continuous_subtype_val.comp i.continuous).tendsto z
  have side:=ctr.eventually (edge_signed_closed_germ R u.val b ordinary)
  have loc:=ctr.eventually (oU.mem_nhds u.property)
  refine ⟨W,N,i,z,w,T,wo,no,zz,iu,wz,ws,agree,st,?_,?_,?_,?_,Tread,?_,?_⟩
  · exact (Tread 0).symm ▸ tg
  · simpa only [Tread 0] using back
  · rw [eq];exact sm
  · simpa only [Tread 0] using inv
  · rw [eq];exact met
  · filter_upwards [loc,side,agree] with y inside sy wy
    refine ⟨inside,?_⟩
    intro a ea
    have pe:a.val.val.point=(i y).val.val.point:=congrArg (fun x:edgeOf R.sectionSet=>x.val.point) ea
    calc
      T y.val=(F.read (w y.val)).1:=Tread _
      _=(F.read a.val.val.point).1:=congrArg (fun m:M=>(F.read m).1) (wy.trans pe.symm)
      _=A.room.actualDoubleAngle (j a).val.val.point:=(angle a (pe.symm ▸ sy)).symm

/-- One *joint* material atlas room is used on both signs, with all nearby
ordinary changes (including their actual inverse derivative and their complete
physical two-slot pairing). No smoothness of the nonsmooth max-cut, choice of
a global generator, or regularity of its ambient projection is imposed. -/
theorem at_every_actual_double_label_one_origin_homeomorphism_supports_the_real_smooth_isometric_ordinary_changes_on_both_physical_faces
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (l:edgeOf R.sectionSet)(both:l.val.point∈H.HplusClosed∩H.HminusClosed):
    ∃(A:H.ActualDoubleAxisMark l.val)(G:A.room.ActualPhysicalFootChart true A.side)(N:A.room.ActualPhysicalFootChart false A.side)
      (U:Set (edgeOf R.sectionSet))(V:Set H.originalPhysicalSeparatedDoubleSurface)(j:U≃ₜV)(u₀:U),
      IsOpen U ∧ IsOpen V ∧ u₀.val=l ∧ (j u₀).val.val=l.val ∧
      ∃T:Set U,IsOpen T ∧ u₀∈T ∧
        ∀u∈T,(u.val.val.point∈H.Hplus→ChangesToTheSamePhysicalCornerOrigin R l A U V j true G u) ∧
              (u.val.val.point∈H.Hminus→ChangesToTheSamePhysicalCornerOrigin R l A U V j false N u):=by
  classical
  obtain ⟨A,G,N,U,V,ou,ov,j,⟨u₀,ce,root⟩,real⟩:=the_actual_R20_double_label_has_its_original_two_maximal_generator_origins R l both
  have center:u₀.val=l:=Subtype.ext ce
  have plus:=the_ordinary_transition_to_this_supplied_genuine_corner_origin_patch_is_the_actual_label_transition R l A both U V ou j u₀ center true G (fun a h=>((real a).1 h).2)
  have minus:=the_ordinary_transition_to_this_supplied_genuine_corner_origin_patch_is_the_actual_label_transition R l A both U V ou j u₀ center false N (fun a h=>((real a).2.1 h).2)
  obtain ⟨T,all,oT,has⟩:=_root_.mem_nhds_iff.mp (plus.and minus)
  exact ⟨A,G,N,U,V,j,u₀,ou,ov,center,root,T,oT,has,fun u h=>all h⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.at_every_actual_double_label_one_origin_homeomorphism_supports_the_real_smooth_isometric_ordinary_changes_on_both_physical_faces
