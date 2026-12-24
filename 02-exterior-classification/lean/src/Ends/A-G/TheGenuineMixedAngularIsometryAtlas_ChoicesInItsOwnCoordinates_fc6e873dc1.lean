import C30RSeatEndsTheTrueStationaryAngularActionOnTheWholeOriginalDegreeSectionIsIndependentOfTheMaterialPhaseRepresentativeAndAgreesWithTheNativeMetricAreaAtlasOfEverySameMarkedComponent
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_SEPARATED_ORIGIN_OF_A_SIGNED_PHASE_SURVIVES_EVERY_FINITE_CHANGE_OF_ITS_REAL_AFFINE_GENERATOR_READINGS_AND_BOTH_OUTGOING_AXES_AT_A_GENUINE_DOUBLE_LABEL_WITHOUT_ASSUMING_PATH_INDEPENDENCE_R6
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- A local ambient reader of the angle used by the real test. Both
directions remember exactly the physical function, not an isometry type. -/
def witnessedPhysicalAngularReader {E:Type*}[TopologicalSpace E][ChartedSpace RealAnglePlane E]
 (q:E→M)(x:E):Prop:=
 let I:=𝓘(ℝ,RealAnglePlane)
 ContMDiffAt I STModel ∞ q x ∧ ∃read:M→RealAnglePlane,
  ContMDiffAt STModel I ∞ read (q x) ∧
  (fun y=>read (q y))=ᶠ[𝓝 x] chartAt RealAnglePlane x

private theorem witnessedAtEnteredRoom {E:Type*}[TopologicalSpace E][ChartedSpace RealAnglePlane E][IsManifold 𝓘(ℝ,RealAnglePlane) ∞ E]
 {H:ClassificationInput (M:=M) (S:=S)}(A:NativeMixedMetricRoom H E)(x:E)
 (named:chartAt RealAnglePlane x=A.chart)(q:E→M)(same:q=ᶠ[𝓝 x] A.anchor):witnessedPhysicalAngularReader q x:=by
 classical
 let I:=𝓘(ℝ,RealAnglePlane)
 have inside:x∈A.chart.source:=named ▸ mem_chart_source _ x
 have coords:ContMDiffAt I I ∞ A.chart x:=by
  rw [←named]
  exact (contMDiffOn_chart (I:=I) (x:=x)).contMDiffAt ((chartAt RealAnglePlane x).open_source.mem_nhds (mem_chart_source _ _))
 have germ:q=ᶠ[𝓝 x] A.write∘A.chart:=
  (same.and (A.chart.open_source.eventually_mem inside)).mono (fun y h=>h.1.trans (A.writeAt y h.2).symm)
 refine ⟨((A.smooth _ (A.chart.map_source inside)).comp x coords).congr_of_eventuallyEq germ,A.read,?_,?_⟩
 · rw [same.self_of_nhds];exact (A.readAt x inside).2
 · filter_upwards [same,A.chart.open_source.eventually_mem inside] with y eq opened
   rw [eq,named];exact (A.readAt y opened).1.symm

/-- Choose the actual physical isometry atlas once. In the ordinary region
its chart is recovered from the event of the given old section. At a true
double mark its ambient reader instead reads the very bifurcation origin
of the specified material registry. The two raw registries may choose
different phase representatives; the proof compares their physical rays
on the genuine open overlap, not just their values at its center. -/
theorem the_angular_isometry_atlas_of_the_actual_signed_degree_keeps_the_original_cut_reader_at_ordinary_points_and_the_given_material_origin_reader_at_its_double_points
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
 {U:Set (edgeOf R.sectionSet)}{b:U→H.originalPhysicalSeparatedDoubleSurface}
 (dyn:NativeMixedLabelDynamics R P k U b)(uo:IsOpen U)(inside:doubleEdgeOf R⊆U)
 (owner:∀x:U,∀n:H.originalPhysicalSeparatedDoubleSurface,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 n.val↔n=b x):
 let E:=edgeOf R.sectionSet;let I:=𝓘(ℝ,RealAnglePlane);let cut:=fun x:E=>x.val.point
 ∃(ch:ChartedSpace RealAnglePlane E)(A:E→NativeMixedMetricRoom H E),letI:ChartedSpace RealAnglePlane E:=ch
 ∃γ:E→RealAnglePlane→L[ℝ]RealAnglePlane→L[ℝ]ℝ, IsManifold I ∞ E ∧
 (∀x v,v≠0→0<γ x v v) ∧ (∀x v w,γ x v w=γ x w v) ∧
 ContMDiff (RModel.prod I) I ∞ (fun z:ℝ×E=>P z.1 z.2) ∧
 (∀s,ContMDiff I I ∞ (P s) ∧ ∀x,∀v w:TangentSpace I x,
    γ (P s x) (mfderiv I I (P s) x v) (mfderiv I I (P s) x w)=γ x v w) ∧
 (∀x,chartAt RealAnglePlane x=(A x).chart) ∧
 (∀i y,y∈(A i).chart.target→∀v w:RealAnglePlane,
    γ ((A i).chart.symm y) (mfderiv I I (A i).chart.symm y v) (mfderiv I I (A i).chart.symm y w)=(A i).gram y v w) ∧
 (∀i y,y∈(A i).chart.target→∀v w:RealAnglePlane,ContDiffAt ℝ ∞ (fun t:RealAnglePlane=>(A i).gram t v w) y) ∧
 (∀x:E,x∉doubleEdgeOf R→witnessedPhysicalAngularReader cut x) ∧
 (∀x:E,x∈doubleEdgeOf R→∀q:E→M,(∀z:E,∀zu:z∈U,q z=(b ⟨z,zu⟩).val.point)→witnessedPhysicalAngularReader q x):=by
 classical
 intro E I cut
 obtain ⟨P',k',V,b',vo,dV,_,dyn',owner',_,A,ch,γ,man,pos,sym,motion,iso,real,dbl,ord,_,back,rows⟩:=
  the_original_degree_section_has_a_single_global_smooth_isometric_angular_action_on_its_entire_mixed_edge_with_the_true_signed_labels_and_the_equivariant_material_origin_on_its_genuine_open_region R
 letI:ChartedSpace RealAnglePlane E:=ch
 letI:IsManifold I ∞ E:=man
 have flow:P=P':=two_physical_stationary_dynamics_on_the_same_R20_section_act_identically_at_every_time_on_every_actual_separated_label R dyn dyn'
 subst P'
 refine ⟨ch,A,γ,man,pos,sym,motion,iso,real,back,rows,?_,?_⟩
 · intro x hx
   apply witnessedAtEnteredRoom (A x) x (real x) cut
   rw [ord x hx]
 · intro x hx q rq
   apply witnessedAtEnteredRoom (A x) x (real x) q
   rw [dbl x hx]
   filter_upwards [uo.eventually_mem (inside hx),vo.eventually_mem (dV hx)] with z zu zv
   have ray:=two_intrinsic_original_generator_markings_of_the_same_material_label_determine_the_same_signed_oriented_physical_ray R k k' dyn.mark dyn'.mark z
   have old: H.OriginalSignedCutRayOrigin (k z).1 (k z).2 (b ⟨z,zu⟩).val:=(owner ⟨z,zu⟩ _).mpr rfl
   have next:= (H.any_finite_walk_of_true_signed_generator_rereadings_and_actual_same_label_double_axis_switches_transports_the_initial_original_separated_origin_without_ambiguity_in_either_direction ray (b ⟨z,zu⟩).val).mp old
   have joint:b ⟨z,zu⟩=b' ⟨z,zv⟩:=(owner' ⟨z,zv⟩ _).mp next
   rw [dif_pos zv, rq z zu, joint]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_angular_isometry_atlas_of_the_actual_signed_degree_keeps_the_original_cut_reader_at_ordinary_points_and_the_given_material_origin_reader_at_its_double_points
