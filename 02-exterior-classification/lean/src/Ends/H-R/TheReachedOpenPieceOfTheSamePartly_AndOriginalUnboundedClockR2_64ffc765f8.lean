import C30RSeatEndsTrueLocalLeftReadingsOfTheMaterialRecutsOnPositiveHalfRoomsGlueToOneGlobalInjectiveSourceOfTheOriginalMarkedComponentUsingTheActualSeparatedEdgeContactsR3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => (ℝ×ℝ)

/-- Keep the actual local inverse of the parametrized cut, which is stronger than
uniqueness of its logarithmic height. The time may grow without limit at the edge. -/
theorem each_mark_of_an_open_reached_piece_lifts_its_actual_positive_injective_recut_to_the_full_original_component_without_bounding_its_stationary_time
 (H:ClassificationInput (M:=M) (S:=S))(S₁:Set H.outside)
 {C:Type*}[TopologicalSpace C](F:StationaryFlow C)(G:Ω×C→M)(W:Set C)(wo:IsOpen W)(m:↥W)
 (κ v:ℝ)(vp:0<v)(Z:Set ↥W)(zo:IsOpen Z)(ym:m∈Z)(t:ℝ×↥W→ℝ)(J:ℝ→ℝ→↥W→M)
 (cut:∀z∈Ioo 0 v×ˢZ,J z.1 (t z) z.2∈(Subtype.val:H.outside→M) '' S₁)
 (inj:∃O∈𝓝 ((0:ℝ),m),(O∩(Ioo (0:ℝ) v×ˢ(univ:Set ↥W))).InjOn (fun z=>J z.1 (t z) z.2))
 (orbit:∀ᶠ z:ℝ×↥W in 𝓝 (0,m),0<z.1→∀s:ℝ,J z.1 s z.2=H.flow.eval (s/κ) (G ((z.1,z.1),F.eval (-(s/κ)) z.2.val))):
 OriginalLocallyInjectivePositiveMaterialSectionAt H S₁ F G m.val:=by
 classical
 let enc:=originalMaterialOpenLift (C:=C) id W m
 have eq:enc m.val=m:=originalMaterialOpenLift_val id W m _ m.property
 have ct:Tendsto enc (𝓝 m.val) (𝓝 m):=originalMaterialOpenLift_tendsto id continuous_id W wo m _ m.property
 have left:∀ᶠ y in 𝓝 m.val,(enc y).val=y:=by
   filter_upwards [wo.mem_nhds m.property] with y hy
   rw [show enc y=⟨y,hy⟩ from originalMaterialOpenLift_val id W m _ hy]
 let Y:=fun z:ℝ×↥W=>J z.1 (t z) z.2
 have up:∀ᶠ z:ℝ×↥W in 𝓝 (0,m),z.1<v:=(continuous_fst.tendsto _).eventually (Iio_mem_nhds vp)
 have mark:∀ᶠ z:ℝ×↥W in 𝓝 (0,m),z.2∈Z:=(continuous_snd.tendsto _).eventually (zo.mem_nhds ym)
 apply an_actual_original_local_injective_material_section_patch_keeps_its_positive_source_injectivity_under_a_two_sided_read_of_the_original_label H S₁ F G m.val m enc Subtype.val eq (by rw [ContinuousAt,eq];exact ct) left (fun z=>t z/κ) Y
 · filter_upwards [orbit,up,mark] with z out lt y
   intro p
   exact ⟨out p (t z),cut z ⟨⟨p,lt⟩,y⟩⟩
 · obtain ⟨O,oh,oj⟩:=inj
   refine ⟨O∩{z:ℝ×↥W|z.1<v},inter_mem oh up,?_⟩
   intro z hz w hw same
   exact oj ⟨hz.1.1,⟨hz.2.1,hz.1.2⟩,mem_univ _⟩ ⟨hw.1.1,⟨hw.2.1,hw.1.2⟩,mem_univ _⟩ same
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_mark_of_an_open_reached_piece_lifts_its_actual_positive_injective_recut_to_the_full_original_component_without_bounding_its_stationary_time
