import C30RSeatEndsEveryGenuineMixedComponentCarriesItsJointlySmoothTrueStationaryAngleActionAndTheVerySameNativeAreaReadersUsedInTheR20BranchIntegral
import TOD6_OTHER_END_ACTUAL_C30R_SIGNED_GENERATOR_LABEL_EQUIVALENCE_HAS_THE_EXACT_ORDINARY_AND_MIXED_NORMAL_FORM_FOR_ALL_PHYSICAL_PHASES_R3
open Set Filter Function Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
private theorem angleSignDeterminedByTrue (a b:Bool)(h:a=true↔b=true):a=b:=by
 cases a <;> cases b <;> simp_all

/-- Both marks use the very same physical generator at an ordinary point
and the two genuine axes of the very same separated corner at a double point. -/
theorem two_intrinsic_original_generator_markings_of_the_same_material_label_determine_the_same_signed_oriented_physical_ray
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (k l:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
 (K:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
 (L:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) l)(x:edgeOf R.sectionSet):
 Relation.ReflTransGen H.OriginalSignedGeneratorReadStep (k x) (l x):=by
 obtain ⟨xk,sk,dk,ok⟩:=K x
 obtain ⟨xl,sl,dl,ol⟩:=L x
 have sign:(k x).1=(l x).1:=angleSignDeterminedByTrue _ _ (sk.trans sl.symm)
 by_cases h:x.val.point∈H.HplusClosed∩H.HminusClosed
 · obtain ⟨A,a⟩:=dk h
   obtain ⟨B,b⟩:=dl h
   have ka:k x=(true,A.phase true):=Prod.ext (sk.mpr h.1) a
   have lb:l x=(true,B.phase true):=Prod.ext (sl.mpr h.1) b
   rw [ka,lb]
   exact Relation.ReflTransGen.single (.corner x.val h A B true true)
 · obtain ⟨_,velocity,_⟩:=ok h
   obtain ⟨_,_,compare⟩:=ol h
   rw [sign] at velocity
   have ray:=((compare (k x).2.2 velocity).2)
   have self:(x.val.point,(k x).2.2)=(k x).2:=Prod.ext xk.symm rfl
   rw [self] at ray
   have one:H.OriginalSignedGeneratorReadStep ((k x).1,(k x).2) ((k x).1,(l x).2):=.ordinary _ _ _ ray
   have same:((k x).1,(l x).2)=l x:=Prod.ext sign rfl
   exact Relation.ReflTransGen.single (same ▸ one)

/-- In particular the source packet's moving angle, used in the recut,
is the angular isometry in the independent genuine area construction. -/
theorem two_physical_stationary_dynamics_on_the_same_R20_section_act_identically_at_every_time_on_every_actual_separated_label
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {P Q:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
 {k l:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}{U V:Set (edgeOf R.sectionSet)}
 {b:U→H.originalPhysicalSeparatedDoubleSurface}{c:V→H.originalPhysicalSeparatedDoubleSurface}
 (A:NativeMixedLabelDynamics R P k U b)(B:NativeMixedLabelDynamics R Q l V c):P=Q:=by
 funext s x
 have common(y:edgeOf R.sectionSet):Relation.ReflTransGen H.OriginalSignedGeneratorReadStep (k y) (l y):=
   two_intrinsic_original_generator_markings_of_the_same_material_label_determine_the_same_signed_oriented_physical_ray R k l A.mark B.mark y
 have rev:Relation.ReflTransGen H.OriginalSignedGeneratorReadStep (l x) (k x):=
   two_intrinsic_original_generator_markings_of_the_same_material_label_determine_the_same_signed_oriented_physical_ray R l k B.mark A.mark x
 have lifted:Relation.ReflTransGen H.OriginalSignedGeneratorReadStep ((l x).1,H.stationaryPhase s (l x).2) ((k x).1,H.stationaryPhase s (k x).2):=
   (H.the_true_finite_generator_label_relation_has_an_exact_normal_form_even_when_no_bifurcation_origin_exists_and_is_preserved_by_the_original_entire_stationary_group.2.2.2 s (l x) (k x)).mpr rev
 exact (B.realizes s x (P s x)).mp ((lifted.trans ((A.realizes s x (P s x)).mpr rfl)).trans (common (P s x)))

theorem the_fixed_original_material_angular_dynamics_of_a_counting_packet_has_its_own_genuine_smooth_area_and_the_same_finite_native_recut_measure
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
 {U:Set (edgeOf R.sectionSet)}{b:U→H.originalPhysicalSeparatedDoubleSurface}
 (A:NativeMixedLabelDynamics R P k U b)(c:edgeComponents R.sectionSet):
 let C:=c.val; let I:=𝓘(ℝ,RealAnglePlane);letI :MeasurableSpace C:=borel C;letI :BorelSpace C:=⟨rfl⟩
 ∃(ch:ChartedSpace RealAnglePlane C)(B:ActualOriginalAngleMetricAtlas C)(μ:Measure C)(θ:StationaryFlow C),
   letI :ChartedSpace RealAnglePlane C:=ch;let K:=𝓘(ℝ,LabelPlane)
   IsManifold I ∞ C ∧ (∀s (p:C),(θ.eval s p).val=P s p.val) ∧
   ContMDiff (RModel.prod I) I ∞ (fun z:ℝ×C=>θ.eval z.1 z.2) ∧
   (∀i,ContMDiffOn I K ∞ (B.chart i) (B.chart i).source) ∧
   (∀i,ContMDiffOn K I ∞ (B.chart i).symm (B.chart i).target) ∧
   IsFiniteMeasure μ ∧ (∀i,μ.restrict (B.chart i).source=(B.localMeasure i).restrict (B.chart i).source) ∧
   (∀i z,z∈(B.chart i).target→0<B.realDensity i z) ∧
   (∀s,∃φ:C≃ₜC,(∀y,φ y=θ.eval s y) ∧ B.Isometry φ) ∧ SamePhysicalReferenceChartCount θ.eval B μ:=by
 classical
 obtain ⟨Q,l,V,c₀,_,_,B,all⟩:=each_component_of_the_real_mixed_edge_of_R20_has_the_same_smooth_stationary_action_native_metric_charts_in_both_directions_and_signed_recut_density R c.property.choose
 have eq:=two_physical_stationary_dynamics_on_the_same_R20_section_act_identically_at_every_time_on_every_actual_separated_label R A B
 subst Q
 exact all c

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_fixed_original_material_angular_dynamics_of_a_counting_packet_has_its_own_genuine_smooth_area_and_the_same_finite_native_recut_measure
