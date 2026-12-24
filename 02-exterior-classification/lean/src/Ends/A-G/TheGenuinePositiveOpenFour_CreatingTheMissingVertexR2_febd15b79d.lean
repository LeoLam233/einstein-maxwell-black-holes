import C30RSeatEndsTheActualPhysicalPositiveQuadrantOfAnOrdinaryMissingArmHasAnOpenSpacetimeInverseAtEachMaterialPointInItsRegisteredFermiCoordinatesR2
import C30RSeatEndsTheSameOriginalOrdinaryArmFermiWriterAndTheWholeBalancedReferenceAgreeAtEveryGenuineHeightInAnyFixedCompactLogarithmicStripOnASingleMarkedGermR3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
local notation "Ω" => (ℝ×ℝ)
variable {C B Y M:Type*}[TopologicalSpace C][TopologicalSpace B][TopologicalSpace Y][TopologicalSpace M]

/-- Only positive, actual vertices. -/
def OriginalPositiveQuadrantRoomGerm (f:Ω×C→M)(i:C):Prop:=
 ∀ᶠ z:Ω×C in 𝓝 ((0:Ω),i),0<z.1.1→0<z.1.2→MaterialRoomAt f z

theorem original_positive_quadrant_written_germ_congr (f g:Ω×C→M)(i:C)
 (ag:∀ᶠ z:Ω×C in 𝓝 (0,i),0<z.1.1→0<z.1.2→f z=g z)
 (reg:OriginalPositiveQuadrantRoomGerm g i):OriginalPositiveQuadrantRoomGerm f i:=by
 filter_upwards [eventually_eventually_nhds.mpr ag,reg] with z same r
 intro p q
 have aa:∀ᶠ x:Ω×C in 𝓝 z,0<x.1.1:=(continuous_fst.fst.tendsto z).eventually (Ioi_mem_nhds p)
 have bb:∀ᶠ x:Ω×C in 𝓝 z,0<x.1.2:=(continuous_fst.snd.tendsto z).eventually (Ioi_mem_nhds q)
 exact originalMaterialRoomAt_congr f g z (by filter_upwards [same,aa,bb] with x h a b using h a b) (r p q)

theorem original_positive_quadrant_open_parameter_change (g:Ω×B→M)(V:OpenPartialHomeomorph (Ω×C) (Ω×B))
 (i:C)(j:B)(h:((0:Ω),i)∈V.source)(v:V ((0:Ω),i)=(0,j))
 (sg:∀z∈V.source,0<z.1.1→0<z.1.2→0<(V z).1.1 ∧ 0<(V z).1.2)
 (reg:OriginalPositiveQuadrantRoomGerm g j):OriginalPositiveQuadrantRoomGerm (g∘V) i:=by
 have t:Tendsto V (𝓝 (0,i)) (𝓝 (0,j)):=v ▸ (V.continuousAt h).tendsto
 filter_upwards [t.eventually reg,V.open_source.mem_nhds h] with z rf hz
 intro p q
 obtain ⟨a,b⟩:=sg z hz p q
 exact originalMaterialRoomAt_comp V g z ⟨V,hz,EventuallyEq.rfl⟩ (rf a b)

theorem open_labels_of_one_actual_mark_expand_a_true_positive_physical_inverse_to_the_entire_original_angular_label_germ
 (ι:C→B)(ie:Topology.IsOpenEmbedding ι)(i:C)(f:Ω×B→M)(g:Ω×C→M)
 (eq:∀ᶠ z:Ω×C in 𝓝 (0,i),0<z.1.1→0<z.1.2→f (z.1,ι z.2)=g z)
 (rg:OriginalPositiveQuadrantRoomGerm g i):OriginalPositiveQuadrantRoomGerm f (ι i):=by
 classical
 letI :Nonempty C:=⟨i⟩
 let W:=ie.toOpenPartialHomeomorph ι
 let A:=(OpenPartialHomeomorph.refl Ω).prod W
 have si:((0:Ω),i)∈A.source:=⟨trivial,trivial⟩
 have s:A ((0:Ω),i)=(0,ι i):=rfl
 have ai:((0:Ω),ι i)∈A.target:=s ▸ A.map_source si
 have up:A.symm ((0:Ω),ι i)=(0,i):=A.left_inv si
 have in0:=original_positive_quadrant_written_germ_congr (f∘A) g i eq rg
 have out:=original_positive_quadrant_open_parameter_change (f∘A) A.symm (ι i) i ai up (fun z _ a b=>⟨a,b⟩) in0
 apply original_positive_quadrant_written_germ_congr f ((f∘A)∘A.symm) (ι i) _ out
 filter_upwards [A.open_target.mem_nhds ai] with z hz
 exact fun _ _=>(congrArg f (A.right_inv hz)).symm

theorem original_angular_normal_scaling_and_swap_is_an_actual_open_coordinate_change
 (u:Bool)(v:C→ℝ)(vc:Continuous v)(vp:∀i,0<v i):
 ∃e:(Ω×C)≃ₜ(Ω×C),∀z,e z=actualOrientedArmNormalPair u v z:=by
 let e:(Ω×C)≃ₜ(Ω×C):={
  toFun:=fun z=>((z.1.1*v z.2,z.1.2*(v z.2)⁻¹),z.2)
  invFun:=fun z=>((z.1.1*(v z.2)⁻¹,z.1.2*v z.2),z.2)
  left_inv:=by intro z; rcases z with ⟨⟨a,b⟩,x⟩; simp [mul_assoc,(vp x).ne']
  right_inv:=by intro z; rcases z with ⟨⟨a,b⟩,x⟩; simp [mul_assoc,(vp x).ne']
  continuous_toFun:=((continuous_fst.fst.mul (vc.comp continuous_snd)).prodMk (continuous_fst.snd.mul ((vc.inv₀ (fun i=>(vp i).ne')).comp continuous_snd))).prodMk continuous_snd
  continuous_invFun:=((continuous_fst.fst.mul ((vc.inv₀ (fun i=>(vp i).ne')).comp continuous_snd)).prodMk (continuous_fst.snd.mul (vc.comp continuous_snd))).prodMk continuous_snd }
 let swap:=((Homeomorph.prodComm ℝ ℝ).prodCongr (Homeomorph.refl C))
 cases u
 · exact ⟨e.trans swap,fun _=>rfl⟩
 · exact ⟨e,fun _=>rfl⟩

theorem the_true_original_open_spacetime_inverses_are_preserved_by_opposite_angular_gauges_and_swapping_the_two_positive_arms
 (u:Bool)(v:C→ℝ)(vc:Continuous v)(vp:∀i,0<v i)(g:Ω×C→M)(i:C)(rg:OriginalPositiveQuadrantRoomGerm g i):
 OriginalPositiveQuadrantRoomGerm (g∘actualOrientedArmNormalPair u v) i:=by
 obtain ⟨e,read⟩:=original_angular_normal_scaling_and_swap_is_an_actual_open_coordinate_change u v vc vp
 let W:=e.toOpenPartialHomeomorph
 have we(z:Ω×C):W z=actualOrientedArmNormalPair u v z:=read z
 have eq:W (0,i)=(0,i):=by rw [we];cases u <;>simp [actualOrientedArmNormalPair]
 have sign(z:Ω×C)(_h:z∈W.source)(p:0<z.1.1)(q:0<z.1.2):
     0<(W z).1.1 ∧ 0<(W z).1.2:=by rw [we];cases u <;>simp [actualOrientedArmNormalPair,mul_pos p (vp _),mul_pos q (inv_pos.mpr (vp _))]
 have f:=original_positive_quadrant_open_parameter_change g W i i trivial eq sign rg
 exact original_positive_quadrant_written_germ_congr _ _ i (Eventually.of_forall (fun z _ _=>congrArg g (we z).symm)) f

theorem a_reached_material_body_with_an_open_original_angular_foot_has_its_positive_physical_four_coordinate_inverses_in_the_actual_label_not_only_in_the_ambient_corner
 (j:C→Y)(je:Topology.IsOpenEmbedding j)(X:ℝ×ℝ×Y→M)(d:ℝ)(dp:0<d)
 (reg:∀x:C,∀a b:ℝ,|a|<d→|b|<d→MaterialRoomAt X (a,b,j x))(i:C):
 OriginalPositiveQuadrantRoomGerm (fun z:Ω×C=>X (z.1.1,z.1.2,j z.2)) i:=by
 classical
 let g:=fun z:Ω×C=>(z.1.1,z.1.2,j z.2)
 have ge:Topology.IsOpenEmbedding g:= (Topology.IsOpenEmbedding.id.prodMap (Topology.IsOpenEmbedding.id.prodMap je)).comp (Homeomorph.prodAssoc ℝ ℝ C).isOpenEmbedding
 letI :Nonempty (Ω×C):=⟨(0,i)⟩
 let W:=ge.toOpenPartialHomeomorph g
 have a:∀ᶠ z:Ω×C in 𝓝 (0,i),z.1.1<d:=(continuous_fst.fst.tendsto ((0:Ω),i)).eventually (Iio_mem_nhds dp)
 have b:∀ᶠ z:Ω×C in 𝓝 (0,i),z.1.2<d:=(continuous_fst.snd.tendsto ((0:Ω),i)).eventually (Iio_mem_nhds dp)
 filter_upwards [a,b] with z za zb
 intro ap bp
 exact originalMaterialRoomAt_comp g X z ⟨W,trivial,EventuallyEq.rfl⟩ (reg z.2 z.1.1 z.1.2 (by rwa [abs_of_pos ap]) (by rwa [abs_of_pos bp]))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_original_open_spacetime_inverses_are_preserved_by_opposite_angular_gauges_and_swapping_the_two_positive_arms
#print axioms EMClassification.C30RSeatEnds.a_reached_material_body_with_an_open_original_angular_foot_has_its_positive_physical_four_coordinate_inverses_in_the_actual_label_not_only_in_the_ambient_corner
