import C30RSeatEndsTheOriginalSignedMaterialChartsOfTheMixedArmGiveTheTrueSmoothAngularReaderAndWriterOfTheSamePhysicalZeroSectionOnItsActualOverlapR3
import C30RSeatEndsTheActualObserverNormalizedNormalExponentialOfOneCompactMaterialCornerBodyHasAUniformSignedSquareOfPhysicalFourDimensionalLocalInversesR3
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => (ℝ×ℝ)
local notation "𝕍" => (ℝ×(ℝ×Ω))

private theorem original_material_angle_maps_an_entire_separated_neighbourhood_filter_and_recovers_the_original_point
    {H:ClassificationInput (M:=M) (S:=S)}(m:H.originalPhysicalSeparatedDoubleSurface)(A:H.ActualDoubleAxisMark m.val):
    let X:=H.originalPhysicalSeparatedDoubleSurface
    let Y:=OriginalCornerTransversePlane A.room.axis
    let old:=A.room.actualAngularLipImmersion;let angle:=A.room.actualDoubleAngle
    let β:=fun u:X=>angle u.val.point
    old 0=m.val.point ∧ β m=0 ∧ ContMDiffAt 𝓘(ℝ,Y) STModel ∞ old 0 ∧
      ContMDiffAt STModel 𝓘(ℝ,Y) ∞ angle m.val.point ∧
      map β (𝓝 m)=𝓝 0 ∧ ∀ᶠ u:X in 𝓝 m,old (β u)=u.val.point:=by
  classical
  intro X Y old angle β
  obtain ⟨j0,r0,js,rs⟩:=A.room.the_true_common_lip_and_its_native_physical_angular_projection_are_smooth_reciprocal_readers_of_exactly_the_selected_double_stratum A.side A.sideRead
  obtain ⟨O,N,oo,_,no,mn,σ,pt,back⟩:=A.the_selected_corner_angle_is_a_homeomorphism_onto_a_relatively_open_neighborhood_of_the_entire_separated_double_stratum_not_only_an_injective_map_into_its_projected_physical_image m.val m.property
  let v:N:=⟨m,mn⟩
  have same:(β ∘ (Subtype.val:N→X))=((Subtype.val:O→Y) ∘ (σ.symm:N→O)):=funext (fun z=>(back z).symm)
  refine ⟨j0,r0,js.self_of_nhds.1,rs.self_of_nhds.1,?_,?_⟩
  · calc
      map β (𝓝 m)=map β (map (Subtype.val:N→X) (𝓝 v)):=by rw [no.isOpenEmbedding_subtypeVal.map_nhds_eq]
      _=map (Subtype.val:O→Y) (map (σ.symm:N→O) (𝓝 v)):=by rw [map_map,map_map,same]
      _=𝓝 0:=by
        rw [σ.symm.map_nhds_eq,oo.isOpenEmbedding_subtypeVal.map_nhds_eq]
        exact congrArg nhds ((back v).trans r0)
  · filter_upwards [no.mem_nhds mn] with u hu
    let w:N:=⟨u,hu⟩
    have hw:((σ (σ.symm w)).val).val.point=old (σ.symm w).val:=(pt (σ.symm w)).1
    rw [σ.apply_symm_apply] at hw
    exact (congrArg old (back w).symm).trans hw.symm

/-- The coordinate changes between the original material angle and an attained
part of the completed arm are the actual physical readers applied after the
other chart's actual angular writer. Both inverse identities hold on full open
angle germs, even if distinct exterior labels project to the same event elsewhere. -/
theorem the_original_material_corner_angle_and_its_actual_completed_arm_chart_have_mutually_inverse_smooth_angular_transitions_on_the_very_same_labelled_overlap
    {H:ClassificationInput (M:=M) (S:=S)}{C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
    (U:Set C)(ou:IsOpen U)(b:U→H.originalPhysicalSeparatedDoubleSurface)(bc:Continuous b)(bo:IsOpenMap b)
    (J:ℝ→ℝ×C→M)(κ:ℝ)
    (each:∀v:U,ActualPhysicalOverlapOfTheSameCompletedWedge J κ v.val (b v).val.point)
    (y:U)(j:𝕍→M)(owned:ActualPhysicalOverlapWrittenBy J κ y.val (b y).val.point j)
    (A:H.ActualDoubleAxisMark (b y).val):
    let c:=chartAt Ω y.val;let z:=c y.val;let W:=fun a:Ω=>j (0,0,a)
    let old:=A.room.actualAngularLipImmersion;let angle:=A.room.actualDoubleAngle
    let forward:=angle∘W
    ∃reader:M→Ω,let backward:=reader∘old
      forward z=0 ∧ backward 0=z ∧
      ContDiffAt ℝ ∞ forward z ∧ ContDiffAt ℝ ∞ backward 0 ∧
      (∀ᶠ a:Ω in 𝓝 z,backward (forward a)=a) ∧
      (∀ᶠ v:OriginalCornerTransversePlane A.room.axis in 𝓝 0, forward (backward v)=v) ∧
      ∀ᶠ u:U in 𝓝 y,W (c u.val)=(b u).val.point ∧ forward (c u.val)=angle (b u).val.point ∧ backward (angle (b u).val.point)=c u.val:=by
  classical
  intro c z W old angle forward
  let X:=H.originalPhysicalSeparatedDoubleSurface
  let Y:=OriginalCornerTransversePlane A.room.axis
  let φ:U→Ω:=c ∘ (Subtype.val:U→C)
  let β:X→Y:=fun m=>angle m.val.point
  let ψ:U→Y:=β∘b
  obtain ⟨reader,w0,ws,rs,left,real⟩:=a_registered_completed_two_axis_chart_has_its_actual_smooth_angular_writer_and_ambient_reader_for_the_same_whole_germ_of_original_corner_points J κ U (fun u:U=>(b u).val.point) each y j owned
  obtain ⟨old0,z0,os,as',mh,proj⟩:=original_material_angle_maps_an_entire_separated_neighbourhood_filter_and_recovers_the_original_point (b y) A
  refine ⟨reader,?_⟩
  intro backward
  have ph:map φ (𝓝 y)=𝓝 z:=by
    dsimp only [φ];rw [←map_map,ou.isOpenEmbedding_subtypeVal.map_nhds_eq,c.map_nhds_eq (mem_chart_source Ω y.val)]
  have ps:map ψ (𝓝 y)=𝓝 (0:Y):=by
    dsimp only [ψ];rw [←map_map,bo.map_nhds_eq bc.continuousAt];exact mh
  have os' : ContMDiffAt STModel 𝓘(ℝ,Y) ∞ angle (W z):=by
    rw [show W z=(b y).val.point from w0]
    exact as'
  have rs' : ContMDiffAt STModel 𝓘(ℝ,Ω) ∞ reader (old 0):=by
    rw [show old 0=(b y).val.point from old0]
    exact rs
  have fw:ContDiffAt ℝ ∞ forward z:=contMDiffAt_iff_contDiffAt.mp (os'.comp z ws)
  have bw:ContDiffAt ℝ ∞ backward 0:=contMDiffAt_iff_contDiffAt.mp (rs'.comp 0 os)
  have pair:∀ᶠ u:U in 𝓝 y,W (φ u)=(b u).val.point ∧ forward (φ u)=ψ u ∧ backward (ψ u)=φ u:=by
    filter_upwards [real,bc.continuousAt.tendsto.eventually proj] with u h h'
    exact ⟨h.1,congrArg angle h.1,(congrArg reader h').trans h.2⟩
  have h0:=pair.self_of_nhds
  have at0:ψ y=0:=z0
  refine ⟨h0.2.1.trans at0,at0 ▸ h0.2.2,fw,bw,?_,?_,pair⟩
  · rw [←ph]
    exact eventually_map.mpr (pair.mono (fun _ h=>(congrArg backward h.2.1).trans h.2.2))
  · rw [←ps]
    exact eventually_map.mpr (pair.mono (fun _ h=>(congrArg forward h.2.2).trans h.2.1))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_material_corner_angle_and_its_actual_completed_arm_chart_have_mutually_inverse_smooth_angular_transitions_on_the_very_same_labelled_overlap
