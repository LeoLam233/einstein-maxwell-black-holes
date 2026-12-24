import C30RSeatEndsTheExactHomeomorphismFromAWhollyAttainedComponentToItsOwnSeparatedPhysicalOriginsTransportsTheirGenuineAngularManifoldWithoutChangingAnyLabel
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

theorem the_exact_material_tag_into_an_open_original_angle_surface_preserves_the_positive_induced_physical_metric_in_its_own_transported_coordinates
 {X C:Type*}[TopologicalSpace X][ChartedSpace Ω X][IsManifold I₂ ∞ X][TopologicalSpace C]
 (H:ClassificationInput (M:=M) (S:=S))(K:TopologicalSpace.Opens X)(e:C≃ₜ↥K)
 (q:X→M)(qs:ContMDiff I₂ STModel ∞ q)(positive:∀x(v:Ω),v≠0→0<H.g (q x) (mfderiv I₂ STModel q x v) (mfderiv I₂ STModel q x v)):
 ∃ch:ChartedSpace Ω C,letI:ChartedSpace Ω C:=ch
   let tag:=fun y:C=>(e y).val;let Q:=q∘tag
   IsManifold I₂ ∞ C ∧ ContMDiff I₂ I₂ ∞ e ∧ ContMDiff I₂ I₂ ∞ e.symm ∧ ContMDiff I₂ STModel ∞ Q ∧
   ∀x(v:Ω),v≠0→0<H.g (Q x) (mfderiv I₂ STModel Q x v) (mfderiv I₂ STModel Q x v):=by
 classical
 obtain ⟨ch,man,es,bs⟩:=transport_the_original_positive_angle_manifold_through_the_exact_same_homeomorphism_of_its_counted_material_labels e
 letI:ChartedSpace Ω C:=ch
 letI:IsManifold I₂ ∞ C:=man
 let tag:=fun y:C=>(e y).val
 let Q:=q∘tag
 have ts:ContMDiff I₂ I₂ ∞ tag:=(contMDiff_subtype_val (U:=K)).comp es
 refine ⟨ch,man,es,bs,qs.comp ts,?_⟩
 intro x v nv
 letI:Nonempty ↥K:=⟨e x⟩
 let emb:=K.isOpen.isOpenEmbedding_subtypeVal
 let E:=emb.toOpenPartialHomeomorph (Subtype.val:↥K→X)
 have full:E.source=univ:=emb.toOpenPartialHomeomorph_source _
 have ev:E= (Subtype.val:↥K→X):=emb.toOpenPartialHomeomorph_apply _
 have rc(y:↥K):E.symm y.val=y:=by
   change E.symm ((Subtype.val:↥K→X) y)=y
   rw [←ev];exact E.left_inv (full.symm ▸ mem_univ y)
 have target:tag x∈E.target:=by change (Subtype.val:↥K→X) (e x)∈E.target;rw [←ev];exact E.map_source (full.symm ▸ mem_univ _)
 have raw:∀ᶠ u in 𝓝 (tag x),(E.symm u).val=u:=by
   filter_upwards [E.open_target.eventually_mem target] with u hu
   exact (congrFun ev (E.symm u)).symm.trans (E.right_inv hu)
 have si:ContMDiffAt I₂ I₂ ∞ E.symm (tag x):=(ContMDiffAt.subtypeVal_comp_iff K E.symm _).mp (contMDiffAt_id.congr_of_eventuallyEq raw)
 let back:=fun u:X=>e.symm (E.symm u)
 have sb:ContMDiffAt I₂ I₂ ∞ back (tag x):=(bs _).comp _ si
 have idc:back ∘ tag=id:=by funext y;change e.symm (E.symm (e y).val)=y;rw [rc,e.symm_apply_apply]
 have dx:mfderiv I₂ I₂ back (tag x) (mfderiv I₂ I₂ tag x v)=v:=by
   have u:=(mfderiv_comp_apply x (sb.mdifferentiableAt (by simp)) ((ts x).mdifferentiableAt (by simp)) (v:TangentSpace I₂ x)).symm
   rw [idc,mfderiv_id] at u
   exact u
 have nz:mfderiv I₂ I₂ tag x v≠0:=fun no=>nv (by rw [←dx,no,map_zero] <;> rfl)
 have ds:=mfderiv_comp_apply x ((qs (tag x)).mdifferentiableAt (by simp)) ((ts x).mdifferentiableAt (by simp)) (v:TangentSpace I₂ x)
 change 0<H.g (q (tag x)) (mfderiv I₂ STModel (q∘tag) x v) (mfderiv I₂ STModel (q∘tag) x v)
 rw [ds]
 exact positive _ _ nz
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_exact_material_tag_into_an_open_original_angle_surface_preserves_the_positive_induced_physical_metric_in_its_own_transported_coordinates
