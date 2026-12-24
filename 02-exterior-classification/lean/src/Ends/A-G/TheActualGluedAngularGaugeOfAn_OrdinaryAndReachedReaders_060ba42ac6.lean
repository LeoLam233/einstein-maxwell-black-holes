import C30RSeatEndsThePhysicalCutReaderAndTheRegisteredDoubleOriginGiveActualReciprocalSmoothChangesToTheMaterialAngleInsideTheChosenCountingAtlasOnTheirOriginalLociR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => RealAnglePlane
local notation "I₂" => 𝓘(ℝ,RealAnglePlane)

/-- The canonical normalization w is read in the three original physical
writers. All three represent the SAME function on the counted open body,
so its smoothness holds in the atlas used for the integral. -/
theorem the_native_angular_gauge_actually_used_by_an_original_partly_missing_tube_is_smooth_in_its_own_measured_component_atlas
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (c:edgeComponents R.sectionSet)(U:Set (edgeOf R.sectionSet))(uo:IsOpen U)(b:U→H.originalPhysicalSeparatedDoubleSurface)(emb:IsOpenEmbedding b)
 [ChartedSpace Ω (edgeOf R.sectionSet)][IsManifold I₂ ∞ (edgeOf R.sectionSet)]
 (q:edgeOf R.sectionSet→M)(actual:∀z:U,q z.val=(b z).val.point)
 (ord:∀z:edgeOf R.sectionSet,z∉doubleEdgeOf R→witnessedPhysicalAngularReader (fun l:edgeOf R.sectionSet=>l.val.point) z)
 (middle:∀z:U,z.val∈c.val→witnessedPhysicalAngularReader q z.val)
 (co:IsOpen c.val)(w:↥c.val→ℝ)(V:Bool→Set (edgeOf R.sectionSet))(A:Bool→Set ↥c.val)(W:Set ↥c.val)
 (vo:∀u,IsOpen (V u))(ao:∀u,IsOpen (A u))(wo:IsOpen W)(cover:(univ:Set ↥c.val)⊆A true∪(A false∪W))
 (single:∀u,∀x∈V u,x∉doubleEdgeOf R)
 (arms:∀up:Bool,∃(av:A up⊆(Subtype.val:↥c.val→_) ⁻¹' V up)(ch:ChartedSpace Ω ↥(V up)),letI:ChartedSpace Ω ↥(V up):=ch
   let p:=fun y:↥(V up)=>y.val.val.point
   IsManifold I₂ ∞ ↥(V up) ∧ ContMDiff I₂ STModel ∞ p ∧
   (∀y:↥(V up),∀l:Ω,l≠0→0<H.actualOrdinarySectionForm p y l l) ∧
   ∃u:↥(V up)→ℝ,ContMDiff I₂ RModel ∞ u ∧ ∀y:↥c.val,∀hy:y∈A up,w y=u ⟨y.val,av hy⟩)
 (reached:let X:=H.originalPhysicalSeparatedDoubleSurface
   ∃(ch:ChartedSpace Ω X)(O:Set X)(u:X→ℝ),letI:ChartedSpace Ω X:=ch
   let p:=fun m:X=>m.val.point
   IsManifold I₂ ∞ X ∧ ContMDiff I₂ STModel ∞ p ∧
   (∀m:X,∀v:Ω,v≠0→0<H.g (p m) (mfderiv I₂ STModel p m v) (mfderiv I₂ STModel p m v)) ∧
   IsOpen O ∧ (∀m∈O,ContMDiffAt I₂ RModel ∞ u m) ∧
   ∀y:↥c.val,∀hy:y∈W,∃hu:y.val∈U,b ⟨y.val,hu⟩∈O ∧ w y=u (b ⟨y.val,hu⟩)):
 let domain:TopologicalSpace.Opens (edgeOf R.sectionSet):=⟨c.val,co⟩
 letI:ChartedSpace Ω ↥c.val:=inferInstanceAs (ChartedSpace Ω domain)
 ContMDiff I₂ RModel ∞ w:=by
 classical
 intro domain
 letI:ChartedSpace Ω ↥c.val:=inferInstanceAs (ChartedSpace Ω domain)
 let iv:=fun x:↥c.val=>x.val
 have isc:ContMDiff I₂ I₂ ∞ iv:=contMDiff_subtype_val (U:=domain)
 have onArm(up:Bool)(y:↥c.val)(hy:y∈A up):ContMDiffAt I₂ RModel ∞ w y:=by
   obtain ⟨av,ch,man,ps,pos,g,gs,agree⟩:=arms up
   letI:ChartedSpace Ω ↥(V up):=ch
   letI:IsManifold I₂ ∞ ↥(V up):=man
   let v:↥(V up):=⟨y.val,av hy⟩
   letI:Nonempty ↥(V up):=⟨v⟩
   let j:OpenPartialHomeomorph ↥(V up) (edgeOf R.sectionSet):=(vo up).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
   have jv(x:↥(V up)):j x=x.val:=congrFun ((vo up).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply _) x
   have js:j.source=univ:=(vo up).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _
   have rev(x:↥(V up)):j.symm x.val=x:=by rw [←jv x];exact j.left_inv (js.symm ▸ mem_univ x)
   have back:ContMDiffAt I₂ I₂ ∞ j.symm y.val:=(the_genuine_ordinary_angular_immersion_of_either_original_arm_has_both_native_changes_to_the_same_measured_cut_reader R (V up) (vo up) v (ord y.val (single up y.val (av hy))) (ps v) (pos v)).2
   have rg:g ∘ (j.symm ∘ iv)=ᶠ[𝓝 y] w:=by
     filter_upwards [(ao up).mem_nhds hy] with z az
     exact (congrArg g (rev (⟨z.val,av az⟩:↥(V up)))).trans (agree z az).symm
   exact (((gs _).comp y (back.comp y (isc y))).congr_of_eventuallyEq rg.symm)
 intro y
 rcases cover (mem_univ y) with left|right|mid
 · exact onArm true y left
 · exact onArm false y right
 · obtain ⟨ch,O,g,man,ps,pos,oo,gs,read⟩:=reached
   let X:=H.originalPhysicalSeparatedDoubleSurface
   letI:ChartedSpace Ω X:=ch
   letI:IsManifold I₂ ∞ X:=man
   obtain ⟨yu,yO,yw⟩:=read y mid
   let v:U:=⟨y.val,yu⟩
   letI:Nonempty U:=⟨v⟩
   let c₀:=uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:U→edgeOf R.sectionSet)
   let f:=c₀.symm.trans (emb.toOpenPartialHomeomorph b)
   have visit(x:U)(cx:x.val∈c.val):x.val∈f.source ∧ f x.val=b x ∧ ContMDiffAt I₂ I₂ ∞ f x.val ∧ ContMDiffAt I₂ I₂ ∞ f.symm (b x):=
     the_genuine_marked_bifurcation_origin_on_the_actual_registered_open_body_has_both_smooth_angular_changes_to_the_same_measured_edge_at_its_true_double_marks R U uo b emb x q actual (middle x cx) (ps (b x)) (pos (b x))
   have v₀:=visit v y.property
   have native:ContMDiffAt I₂ RModel ∞ (g∘(f∘iv)) y:=by
     apply ContMDiffAt.comp _ _ (v₀.2.2.1.comp y (isc y))
     change ContMDiffAt I₂ RModel ∞ g (f v.val)
     rw [v₀.2.1];exact gs _ yO
   apply native.congr_of_eventuallyEq
   filter_upwards [wo.mem_nhds mid] with z wz
   obtain ⟨uz,_,val⟩:=read z wz
   exact val.trans (congrArg g (visit (⟨z.val,uz⟩:U) z.property).2.1).symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_native_angular_gauge_actually_used_by_an_original_partly_missing_tube_is_smooth_in_its_own_measured_component_atlas
