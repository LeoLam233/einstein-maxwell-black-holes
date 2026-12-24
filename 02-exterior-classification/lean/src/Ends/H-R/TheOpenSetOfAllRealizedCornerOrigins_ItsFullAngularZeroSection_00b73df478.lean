import C30RSeatEndsOnTheEntireRegisteredMiddleOfTheOriginalCountingBodyTheActualTwoNormalMaterialWriterOwnsItsSmoothFourDimensionalInverseAtEveryPointOfOneGenuineOpenRoomR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "L" => (ModelWithCorners.prod I₂ I₂)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

theorem the_whole_original_open_set_of_actually_attained_physical_origins_keeps_the_two_normal_exponential_with_its_own_smooth_inverse_near_its_actual_angular_zero_section
 (H:ClassificationInput (M:=M) (S:=S))(K:TopologicalSpace.Opens H.originalPhysicalSeparatedDoubleSurface)
 (A:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
 [ChartedSpace Ω H.originalPhysicalSeparatedDoubleSurface][IsManifold I₂ ∞ H.originalPhysicalSeparatedDoubleSurface]
 (read:∀m:H.originalPhysicalSeparatedDoubleSurface,witnessedPhysicalAngularReader (fun x:H.originalPhysicalSeparatedDoubleSurface=>x.val.point) m)
 (leg:∀m∈K,SameOriginalMaterialObserverLegReading H A h m):
 let X:=H.originalPhysicalSeparatedDoubleSurface;let C:=↥K
 let q:=fun m:X=>m.val.point
 let phase:=originalCornerNormalPhase q (fun m=>(A m).gaugedOutgoing (h m)) (fun m=>(A m).gaugedIncoming (h m))
 let Y:=fun z:Ω×C=>H.actualExpBase (phase z.2.val z.1.1 z.1.2)
 ∀m:C,∀ᶠ z:Ω×C in 𝓝 (0,m),∃B:OpenPartialHomeomorph (Ω×C) M,
   z∈B.source ∧ Y=ᶠ[𝓝 z]B ∧ ContMDiffAt L STModel ∞ Y z ∧ ContMDiffAt STModel L ∞ B.symm (Y z):=by
 classical
 intro X C q phase Y m
 letI:Nonempty C:=⟨m⟩
 let inc:=fun y:C=>y.val
 have cs:ContMDiff I₂ I₂ ∞ inc:=contMDiff_subtype_val (U:=K)
 have mr(y:C):MaterialRoomAt inc y:=by
   let emb:=K.isOpen.isOpenEmbedding_subtypeVal
   let E:=emb.toOpenPartialHomeomorph (Subtype.val:C→X)
   have source:E.source=univ:=emb.toOpenPartialHomeomorph_source _
   have eq:(E:C→X)=inc:=emb.toOpenPartialHomeomorph_apply _
   exact ⟨E,source.symm ▸ mem_univ y,eq.symm.eventuallyEq⟩
 have reader(y:C):witnessedPhysicalAngularReader (fun z:C=>q (inc z)) y:=by
   obtain ⟨sm,o,os,atP⟩:=read y.val
   refine ⟨sm.comp y (cs y),o,os,?_⟩
   filter_upwards [(cs y).continuousAt.tendsto.eventually atP] with z hz
   exact hz
 have hyp(y:C)(_hy:y∈(univ:Set C)):ContinuousAt inc y ∧ ContMDiffAt I₂ STModel ∞ (fun z:C=>(inc z).val.point) y ∧ SameOriginalMaterialObserverLegReading H A h (inc y):=
   ⟨(cs y).continuousAt,(reader y).1,leg y.val y.property⟩
 have sm:∀ᶠ z:Ω×C in 𝓝 (0,m),ContMDiffAt L STModel ∞ Y z:=
   the_same_material_exponential_is_smooth_on_a_genuinely_open_four_dimensional_neighbourhood_of_each_middle_zero H A h univ isOpen_univ inc hyp m (mem_univ _)
 obtain ⟨G,gs,gr,gi⟩:=
   the_two_true_observer_normalized_material_legs_and_the_measured_label_at_their_actual_common_foot_have_one_physical_inverse_smooth_in_the_original_four_variables H A h inc m (mr m) (reader m) (leg _ m.property)
 exact an_actual_four_dimensional_writer_with_an_inverse_first_jet_at_its_center_and_a_genuinely_smooth_open_forward_room_keeps_its_own_smooth_inverse_at_nearby_points Y (0,m) G gs gr gi sm

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_whole_original_open_set_of_actually_attained_physical_origins_keeps_the_two_normal_exponential_with_its_own_smooth_inverse_near_its_actual_angular_zero_section
