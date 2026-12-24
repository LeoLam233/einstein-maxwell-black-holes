import C30RSeatEndsTheOriginalFourDimensionalReadersOfAGenuineArmRemainTheVerySameChosenZeroTimePhysicalExponentialAndAngularRoomsWhenTheComponentIsGluedR2
import C30RSeatEndsTheTwoSeamMatchedCompletedArmsAndTheirActualMaterialMiddleGlueOnTheOriginalCompactAngularLabelSurfaceIntoOneUniformPositiveNormalSquareR2
open Set Filter Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
def partialMaterialMiddleFlight {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)(U:Set (edgeOf R.sectionSet))
    (b:U→H.originalPhysicalSeparatedDoubleSurface)(B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(z:Ω×↥c.val):M:=by
  classical
  exact if u:z.2.val∈U then
    let m:=b ⟨z.2.val,u⟩
    H.actualExpBase (m.val.point,z.1.1 • (B m).gaugedOutgoing (h m)+z.1.2 • (B m).gaugedIncoming (h m))
  else z.2.val.val.point

def ActualUniformNamedPhysicalNormalTube {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
    (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
    (K V:Bool→Set (edgeOf R.sectionSet))(T a:ℝ)(A:Bool→Set ↥c.val)(W:Set ↥c.val):Prop:=
    ∃(Uread:∀s:Bool,↥(V s)→Set ↥(V s))(write:∀s:Bool,↥(V s)→Ω×↥(V s)→M),
      (∀s,IsCompact (K s) ∧ K s⊆V s ∧ IsOpen (V s) ∧
        (∀y∈V s,y.val.point∈(if s then H.Hplus else H.Hminus)) ∧
        ∃(vc:V s⊆c.val)(inv:∀t y,y∈V s→P t y∈V s),
          let w:↥(V s)→↥c.val:=fun y=>⟨y.val,vc y.property⟩
          ActualNamedRegisteredOriginalArmWithAllPhysicalFlights R P k U b s (V s) inv T a B h (w ⁻¹' (closure (A s)∩closure W)) (Uread s) (write s)) ∧
      let ι:↥c.val→edgeOf R.sectionSet:=Subtype.val
      let D:=originalMixedNormalPatchRoom ι A W V Uread
      let J:=originalMixedNormalPatchEvent ι V write (partialMaterialMiddleFlight R c U b B h)
      ∃(reader:↥c.val→OriginalMixedNormalPatchIndex V)(F:Finset ↥c.val)(K':↥c.val→Set ↥c.val)(ε:ℝ)(f:Ω×↥c.val→M),
        0<ε ∧ (∀i,IsCompact (K' i) ∧ K' i⊆D (reader i)) ∧ (∀y:↥c.val,∃i∈F,y∈interior (K' i)) ∧
        ∀n:Ω,0<n.1→n.1<ε→0<n.2→n.2<ε→
          (∀y:↥c.val,f (n,y)∈H.outside) ∧ ∀i∈F,∀y∈K' i,f (n,y)=J (reader i) (n,y)

theorem the_two_physical_calibrated_arms_and_their_genuine_material_middle_produce_one_uniform_named_normal_flight_on_the_whole_original_compact_component
    {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
    (U:Set (edgeOf R.sectionSet))(uo:IsOpen U)(b:U→H.originalPhysicalSeparatedDoubleSurface)(bc:Continuous b)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
    (K V:Bool→Set (edgeOf R.sectionSet))(T a:ℝ)(A:Bool→Set ↥c.val)(W:Set ↥c.val)
    (ao:∀s,IsOpen (A s))(av:∀s,closure (A s)⊆Subtype.val ⁻¹' V s)(sep:Disjoint (closure (A true)) (closure (A false)))
    (wo:IsOpen W)(wu:closure W⊆Subtype.val ⁻¹' U)(covers:(univ:Set ↥c.val)⊆A true∪(A false∪W))
    (L:Set H.originalPhysicalSeparatedDoubleSurface)(lread:∀m,m∈L↔∃u:↥c.val,u∈closure W ∧ ∃h:u.val∈U,b ⟨u.val,h⟩=m)
    (mid:∀l∈L,∀ᶠ z:Ω×H.originalPhysicalSeparatedDoubleSurface in 𝓝 (0,l),0<z.1.1→0<z.1.2→
        H.actualExpBase (z.2.val.point,z.1.1 • (B z.2).gaugedOutgoing (h z.2)+z.1.2 • (B z.2).gaugedIncoming (h z.2))∈H.outside)
    (arms:∀s,IsCompact (K s) ∧ K s⊆V s ∧ IsOpen (V s) ∧
        (∀y∈V s,y.val.point∈(if s then H.Hplus else H.Hminus)) ∧
        ∃(vc:V s⊆c.val)(inv:∀t y,y∈V s→P t y∈V s),
          let w:↥(V s)→↥c.val:=fun y=>⟨y.val,vc y.property⟩
          ActualSeamCalibratedOriginalArm R P k U b s (V s) inv T a B h (w ⁻¹' (closure (A s)∩closure W))):
    ActualUniformNamedPhysicalNormalTube R c P k U b B h K V T a A W:=by
  classical
  let E:=edgeOf R.sectionSet;let C:=↥c.val
  letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  letI :T2Space C:=inferInstanceAs (T2Space ↥c.val)
  obtain ⟨l,lc⟩:=c.property
  have compact:IsCompact c.val:=by
    rw [←lc]
    exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
  letI :CompactSpace C:=isCompact_iff_compactSpace.mp compact
  let ι:C→E:=Subtype.val
  have data(s:Bool):IsCompact (K s) ∧ K s⊆V s ∧ IsOpen (V s) ∧ (∀y∈V s,y.val.point∈(if s then H.Hplus else H.Hminus)) ∧ V s⊆c.val ∧ ∀t y,y∈V s→P t y∈V s:=by
    obtain ⟨s₁,s₂,s₃,s₄,vc,inv,_⟩:=arms s
    exact ⟨s₁,s₂,s₃,s₄,vc,inv⟩
  let vc:=fun s=>(data s).2.2.2.2.1
  let inv:=fun s=>(data s).2.2.2.2.2
  let w:=fun (s:Bool)(y:V s)=>(⟨y.val,vc s y.property⟩:C)
  let seam:=fun s=>(w s) ⁻¹' (closure (A s)∩closure W)
  have owned(s:Bool):seam s⊆Subtype.val ⁻¹' U:=fun y hy=>wu hy.2
  have arm(s:Bool):ActualSeamCalibratedOriginalArm R P k U b s (V s) (inv s) T a B h (seam s):=by
    obtain ⟨_,_,_,_,v',i',a'⟩:=arms s;exact a'
  have name(s:Bool):=an_actual_original_signed_material_arm_exposes_its_own_physical_room_names_and_the_same_two_parameter_writers_for_global_gluing R P k U b s (V s) (inv s) T a B h (seam s)
    (each_seam_calibrated_original_arm_of_the_marked_degree_section_produces_its_actual_normal_flight_atlas_on_the_entire_open_wedge_and_matches_the_material_body_on_every_true_seam R P k U uo b s (V s) (inv s) T a B h (seam s) (owned s) (arm s))
  choose Uread write named op doc ov agrees using name
  refine ⟨Uread,write,fun s=>⟨(data s).1,(data s).2.1,(data s).2.2.1,(data s).2.2.2.1,vc s,inv s,named s⟩,?_⟩
  let X:=H.originalPhysicalSeparatedDoubleSurface
  let J:=partialMaterialMiddleFlight R c U b B h
  have ic:Continuous ι:=continuous_subtype_val
  have av₀(s:Bool):A s⊆ι ⁻¹' V s:=subset_closure.trans (av s)
  have wu₀:W⊆ι ⁻¹' U:=subset_closure.trans wu
  have mm(y:C)(yw:y∈W):∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→J z∈H.outside:=by
    let i:U:=⟨ι y,wu₀ yw⟩
    have li:b i∈L:=(lread _).mpr ⟨y,subset_closure yw,wu₀ yw,rfl⟩
    let m:=b∘originalMaterialOpenLift ι U i
    have cm:Tendsto m (𝓝 y) (𝓝 (b i)):=(bc.tendsto i).comp (originalMaterialOpenLift_tendsto ι ic U uo i y i.property)
    have cs:Tendsto (Prod.snd:Ω×C→C) (𝓝 (0,y)) (𝓝 y):=continuous_snd.continuousAt
    have cm':Tendsto (fun z:Ω×C=>(z.1,m z.2)) (𝓝 (0,y)) (𝓝 (0,b i)):=(show Tendsto (Prod.fst:Ω×C→Ω) (𝓝 (0,y)) (𝓝 0) from continuous_fst.continuousAt).prodMk_nhds (cm.comp cs)
    have st:∀ᶠ z:Ω×C in 𝓝 (0,y),ι z.2∈U:=cs.eventually ((uo.preimage ic).mem_nhds i.property)
    filter_upwards [cm'.eventually (mid (b i) li),st] with z hit hy
    intro p q
    have eq:m z.2=b ⟨ι z.2,hy⟩:=congrArg b (originalMaterialOpenLift_val ι U i z.2 hy)
    have v:=hit p q
    change H.actualExpBase ((m z.2).val.point,z.1.1 • (B (m z.2)).gaugedOutgoing (h (m z.2))+z.1.2 • (B (m z.2)).gaugedIncoming (h (m z.2)))∈H.outside at v
    rw [eq] at v
    simpa only [J,partialMaterialMiddleFlight,dif_pos (show z.2.val∈U from hy)] using v
  apply onsite_matching_original_arm_flights_and_their_genuine_material_middle_glue_over_the_whole_compact_separated_component_with_one_uniform_radius ι ic V (fun s=>(data s).2.2.1) A ao av₀ (sep.mono subset_closure subset_closure) W wo covers Uread op write J H.outside doc ov mm
  intro s i y ya yw hy
  let p:V s:=⟨ι y,av₀ s ya⟩
  have ps:p∈seam s:=⟨subset_closure ya,subset_closure yw⟩
  let lift:=originalMaterialOpenLift ι (V s) i
  have lc:Tendsto lift (𝓝 y) (𝓝 p):=originalMaterialOpenLift_tendsto ι ic _ (data s).2.2.1 i y p.property
  have cs:Tendsto (Prod.snd:Ω×C→C) (𝓝 (0,y)) (𝓝 y):=continuous_snd.continuousAt
  have tc:Tendsto (fun z:Ω×C=>(z.1,lift z.2)) (𝓝 (0,y)) (𝓝 (0,p)):=(show Tendsto (Prod.fst:Ω×C→Ω) (𝓝 (0,y)) (𝓝 0) from continuous_fst.continuousAt).prodMk_nhds (lc.comp cs)
  have stay:∀ᶠ z:Ω×C in 𝓝 (0,y),z.2∈A s ∧ z.2∈W:=cs.eventually (((ao s).inter wo).mem_nhds ⟨ya,yw⟩)
  filter_upwards [tc.eventually (agrees s i p ps hy),stay] with z eq hz
  intro a' b'
  have vb:=av₀ s hz.1
  have ut:=wu₀ hz.2
  have eqv:(lift z.2).val=ι z.2:=congrArg Subtype.val (originalMaterialOpenLift_val ι (V s) i z.2 vb)
  have ut':(lift z.2).val∈U:=eqv.symm ▸ ut
  have same:(⟨(lift z.2).val,ut'⟩:U)=⟨ι z.2,ut⟩:=Subtype.ext eqv
  have value:=eq ut' a' b'
  change write s i (z.1,lift z.2)=H.actualExpBase ((b ⟨(lift z.2).val,ut'⟩).val.point,z.1.1 • (B (b ⟨(lift z.2).val,ut'⟩)).gaugedOutgoing (h (b ⟨(lift z.2).val,ut'⟩))+z.1.2 • (B (b ⟨(lift z.2).val,ut'⟩)).gaugedIncoming (h (b ⟨(lift z.2).val,ut'⟩))) at value
  rw [same] at value
  simpa only [J,partialMaterialMiddleFlight,dif_pos (show z.2.val∈U from ut)] using value
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_two_physical_calibrated_arms_and_their_genuine_material_middle_produce_one_uniform_named_normal_flight_on_the_whole_original_compact_component
