import C30RSeatEndsConnectedWindows
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_AMBIENT_SPACELIKE_FINITE_FACE_CUTS_EVERY_TRUE_NULL_FOLIATION_IN_ONE_SMOOTH_PHYSICAL_CLOCK_GRAPH_IN_ITS_OWN_SCREEN
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
/-- At an actual ordinary finite label of R20, a true smooth written
tube with nonzero null time column transversely reads THE SAME S1 on
the full DOC side by a smooth height over radius and two angles. Both
the physical defining function and its spacelike kernel are produced
by R20; the tube is not a parametrization of an assumed section. -/
theorem at_each_true_ordinary_finite_label_the_same_original_section_itself_has_its_actual_local_smooth_material_clock_height_over_radius_and_the_two_angle_coordinates
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (l:edgeOf R.sectionSet)(ord:(l.val.point∈H.HplusClosed ∧ l.val.point∉H.HminusClosed) ∨
                                  (l.val.point∈H.HminusClosed ∧ l.val.point∉H.HplusClosed))
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
    (C:E×ℝ→M)(a:E)(t:ℝ)(point:C (a,t)=l.val.point)
    (smooth:ContMDiffAt 𝓘(ℝ,E×ℝ) STModel ∞ C (a,t))
    (null:let k:=mfderiv 𝓘(ℝ,E×ℝ) STModel C (a,t) (0,1); k≠0 ∧ H.g (C (a,t)) k k=0):
    ∃b:E→ℝ,b a=t ∧ ContDiffAt ℝ ∞ b a ∧
      ∀ᶠ z in 𝓝 (a,t),∀out:C z∈H.outside,(⟨C z,out⟩:H.outside)∈R.sectionSet ↔ z.2=b z.1:=by
  obtain ⟨_,_,_,faces⟩:=R.mixed
  obtain ⟨s,y,A,V,U,Vo,Vinside,germ,Uo,center,_,read,_⟩:=faces l
  have whole:l.val.germ=𝓝[H.outside] l.val.point:=H.other_end_actual_ordinary_label_is_single_exterior_germ l.val ord
  have v:∀ᶠ u in 𝓝 l.val.point,(u∈V)=(u∈H.outside):=nhdsWithin_eq_iff_eventuallyEqSet.mp (germ.symm.trans whole)
  let K:Set M:={p|A.rho p=0}
  have atP:ContMDiffAt STModel RModel ∞ A.rho (C (a,t)):=point.symm ▸ A.rho_smooth
  have rz:A.rho (C (a,t))=0:=by rw [point];exact A.rho_zero
  have positive:∀w:TVec (C (a,t)),w≠0→mfderiv STModel RModel A.rho (C (a,t)) w=0→0<H.g (C (a,t)) w w:=by rw [point];exact A.tangent_positive
  obtain ⟨b,b0,bs,ident⟩:=H.a_true_ambient_finite_section_with_its_spacelike_differential_kernel_cuts_the_actual_nonzero_null_coordinate_curves_in_one_smooth_native_clock_graph C a t smooth K A.rho atP rz (Eventually.of_forall (fun _=>Iff.rfl)) positive null
  have cv:Tendsto C (𝓝 (a,t)) (𝓝 l.val.point):=point ▸ smooth.continuousAt.tendsto
  refine ⟨b,b0,bs,?_⟩
  filter_upwards [ident,cv.eventually v,cv.eventually (Uo.mem_nhds center)] with z iz vz uz
  intro hz
  have fixed: C z∈V:=Iff.of_eq vz |>.mpr hz
  exact (read ⟨C z,hz⟩ ⟨uz,fixed⟩).trans iz
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.at_each_true_ordinary_finite_label_the_same_original_section_itself_has_its_actual_local_smooth_material_clock_height_over_radius_and_the_two_angle_coordinates
