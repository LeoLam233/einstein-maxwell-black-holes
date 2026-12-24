import C30RSeatEndsTheGenuineMixedAngularIsometryAtlasRecognizesTheSameMaterialCutAndTheSameRegisteredOriginAcrossIndependentPhaseChoicesInItsOwnCoordinates
import C30RSeatEndsTheOrdinaryAndReachedPartsOfTheSameOriginalAngularLabelGluingHaveSmoothReciprocalStructuresWhereTheyWriteTheSameImmersedPhysicalScreenR3
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => RealAnglePlane
local notation "A₂" => 𝓘(ℝ,RealAnglePlane)
variable {C Z:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold A₂ ∞ C]
 [TopologicalSpace Z][ChartedSpace Ω Z][IsManifold A₂ ∞ Z]

private theorem smoothFromReader (q:C→M)(x:C)(r:witnessedPhysicalAngularReader q x)
 (u:Z→C)(z:Z)(hc:ContinuousAt u z)(xz:u z=x)(s:ContMDiffAt A₂ STModel ∞ (q∘u) z):
 ContMDiffAt A₂ A₂ ∞ u z:=by
 classical
 obtain ⟨_,reader,ds,rd⟩:=r
 let e:=chartAt Ω x
 have eq:(e∘u)=ᶠ[𝓝 z] reader∘(q∘u):=by
   have t:Tendsto u (𝓝 z) (𝓝 x):=xz ▸ hc.tendsto
   exact (t.eventually rd).mono (fun _ g=>g.symm)
 have dr:ContMDiffAt STModel A₂ ∞ reader ((q∘u) z):=by simpa only [Function.comp_apply,xz] using ds
 have ent:u z∈e.source:=xz ▸ mem_chart_source Ω x
 have inv:ContMDiffAt A₂ A₂ ∞ e.symm ((e∘u) z):=
   (contMDiffOn_chart_symm (I:=A₂) (x:=x)).contMDiffAt (e.open_target.mem_nhds (e.map_source ent))
 have co:ContMDiffAt A₂ A₂ ∞ (e∘u) z:=(dr.comp z s).congr_of_eventuallyEq eq
 apply (inv.comp z co).congr_of_eventuallyEq
 filter_upwards [hc.tendsto.eventually (e.open_source.mem_nhds ent)] with v hv
 exact (e.left_inv hv).symm

/-- When both chart systems read the very same physical immersion, their
open identification is smooth both ways.  No identification of independently
chosen manifold structures is an input. -/
theorem the_two_physical_angle_systems_which_read_the_same_witnessed_screen_are_smoothly_reciprocal_on_their_actual_open_identification
 {H:ClassificationInput (M:=M) (S:=S)}(e:OpenPartialHomeomorph C Z)(x:C)(hx:x∈e.source)
 (q:C→M)(u:Z→M)(one:witnessedPhysicalAngularReader q x)
 (two:ContMDiffAt A₂ STModel ∞ u (e x))
 (positive:∀v:Ω,v≠0→0<H.g (u (e x)) (mfderiv A₂ STModel u (e x) v) (mfderiv A₂ STModel u (e x) v))
 (same:u∘e=ᶠ[𝓝 x] q):ContMDiffAt A₂ A₂ ∞ e x ∧ ContMDiffAt A₂ A₂ ∞ e.symm (e x):=by
 classical
 have rank:Injective (mfderiv A₂ STModel u (e x)):=by
   apply (injective_iff_map_eq_zero _).2
   intro v h
   by_contra ne
   have bad:=positive v ne
   rw [h] at bad
   simpa using bad
 have there:=e.map_source hx
 have back:q∘e.symm=ᶠ[𝓝 (e x)] u:=by
   have t:Tendsto e.symm (𝓝 (e x)) (𝓝 x):=by
     simpa only [e.left_inv hx] using (e.symm.continuousAt there).tendsto
   filter_upwards [t.eventually same,e.open_target.eventually_mem there] with y h hy
   change u (e (e.symm y))=q (e.symm y) at h
   rw [e.right_inv hy] at h
   exact h.symm
 refine ⟨the_native_smoothness_of_an_actual_original_angular_reader_follows_from_the_smoothness_of_its_same_physical_screen_values u (e x) two rank e x rfl (e.continuousAt hx) (one.1.congr_of_eventuallyEq same),?_⟩
 exact smoothFromReader q x one e.symm (e x) (e.symm.continuousAt there) (e.left_inv hx) (two.congr_of_eventuallyEq back)

/-- At a true cut mark of either ordinary sign take the OPEN LABEL INCLUSION
itself, not an arbitrary replacement chart. Its local inverse is the actual
conversion from the measured edge atlas to the given material arm. -/
theorem the_genuine_ordinary_angular_immersion_of_either_original_arm_has_both_native_changes_to_the_same_measured_cut_reader
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 [ChartedSpace Ω (edgeOf R.sectionSet)][IsManifold A₂ ∞ (edgeOf R.sectionSet)]
 (V:Set (edgeOf R.sectionSet))(vo:IsOpen V)[Nonempty V][ChartedSpace Ω V][IsManifold A₂ ∞ V]
 (y:V)(mark:witnessedPhysicalAngularReader (fun l:edgeOf R.sectionSet=>l.val.point) y.val)
 (s:ContMDiffAt A₂ STModel ∞ (fun z:V=>z.val.val.point) y)
 (pos:∀v:Ω,v≠0→0<H.actualOrdinarySectionForm (fun z:V=>z.val.val.point) y v v):
 let incl:=vo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:V→edgeOf R.sectionSet)
 ContMDiffAt A₂ A₂ ∞ incl y ∧ ContMDiffAt A₂ A₂ ∞ incl.symm y.val:=by
 classical
 intro incl
 have src:y∈incl.source:=by rw [vo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source];exact mem_univ _
 have act(z:V):incl z=z.val:=congrFun (vo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply _) z
 have back:incl.symm y.val=y:=by rw [←act y];exact incl.left_inv src
 have trg:y.val∈incl.symm.source:=act y ▸ incl.map_source src
 have eq:(fun z:V=>z.val.val.point)∘incl.symm=ᶠ[𝓝 y.val] (fun z:edgeOf R.sectionSet=>z.val.point):=by
   filter_upwards [incl.open_target.eventually_mem trg] with l hl
   exact congrArg (fun z:edgeOf R.sectionSet=>z.val.point) ((act (incl.symm l)).symm.trans (incl.right_inv hl))
 obtain ⟨sw,wr⟩:=the_two_physical_angle_systems_which_read_the_same_witnessed_screen_are_smoothly_reciprocal_on_their_actual_open_identification (H:=H)
   incl.symm y.val trg (fun z:edgeOf R.sectionSet=>z.val.point) (fun z:V=>z.val.val.point) mark (back.symm ▸ s) (back.symm ▸ pos) eq
 exact ⟨back ▸ wr,sw⟩

/-- At a genuine double label the conversion is the open embedding supplied
by THIS b. It represents exactly the selected material origin on a whole
neighbourhood of that label, not only at the point. -/
theorem the_genuine_marked_bifurcation_origin_on_the_actual_registered_open_body_has_both_smooth_angular_changes_to_the_same_measured_edge_at_its_true_double_marks
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 [ChartedSpace Ω (edgeOf R.sectionSet)][IsManifold A₂ ∞ (edgeOf R.sectionSet)]
 (U:Set (edgeOf R.sectionSet))(uo:IsOpen U)(b:U→H.originalPhysicalSeparatedDoubleSurface)
 (embedded:IsOpenEmbedding b) [Nonempty U][ChartedSpace Ω H.originalPhysicalSeparatedDoubleSurface][IsManifold A₂ ∞ H.originalPhysicalSeparatedDoubleSurface]
 (x:U)(q:edgeOf R.sectionSet→M)(same:∀z:U,q z.val=(b z).val.point)(mark:witnessedPhysicalAngularReader q x.val)
 (s:ContMDiffAt A₂ STModel ∞ (fun m:H.originalPhysicalSeparatedDoubleSurface=>m.val.point) (b x))
 (pos:∀v:Ω,v≠0→0<H.actualOrdinarySectionForm (fun m:H.originalPhysicalSeparatedDoubleSurface=>m.val.point) (b x) v v):
 let c:=uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:U→edgeOf R.sectionSet)
 let f:=c.symm.trans (embedded.toOpenPartialHomeomorph b)
 x.val∈f.source ∧ f x.val=b x ∧ ContMDiffAt A₂ A₂ ∞ f x.val ∧ ContMDiffAt A₂ A₂ ∞ f.symm (b x):=by
 classical
 intro c f
 let b₀:=embedded.toOpenPartialHomeomorph b
 have ca(z:U):c z=z.val:=congrFun (uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply _) z
 have ba(z:U):b₀ z=b z:=congrFun (embedded.toOpenPartialHomeomorph_apply _) z
 have cs:c.source=univ:=uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _
 have bs:b₀.source=univ:=embedded.toOpenPartialHomeomorph_source _
 have back:c.symm x.val=x:=by rw [←ca x];exact c.left_inv (cs.symm ▸ mem_univ _)
 have ct:x.val∈c.target:=ca x ▸ c.map_source (cs.symm ▸ mem_univ x)
 have fs:x.val∈f.source:=⟨ct,bs.symm ▸ mem_univ _⟩
 have center:f x.val=b x:=by change b₀ (c.symm x.val)=b x;rw [back,ba]
 have eq:(fun m:H.originalPhysicalSeparatedDoubleSurface=>m.val.point)∘f=ᶠ[𝓝 x.val] q:=by
   filter_upwards [c.open_target.eventually_mem ct] with z hz
   have zc:(c.symm z).val=z:=(ca _).symm.trans (c.right_inv hz)
   change (b₀ (c.symm z)).val.point=q z
   rw [ba,←same,zc]
 obtain ⟨fw,bw⟩:=the_two_physical_angle_systems_which_read_the_same_witnessed_screen_are_smoothly_reciprocal_on_their_actual_open_identification (H:=H)
   f x.val fs q (fun m:H.originalPhysicalSeparatedDoubleSurface=>m.val.point) mark (center.symm ▸ s) (center.symm ▸ pos) eq
 exact ⟨fs,center,fw,center ▸ bw⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_ordinary_angular_immersion_of_either_original_arm_has_both_native_changes_to_the_same_measured_cut_reader
#print axioms EMClassification.C30RSeatEnds.the_genuine_marked_bifurcation_origin_on_the_actual_registered_open_body_has_both_smooth_angular_changes_to_the_same_measured_edge_at_its_true_double_marks
