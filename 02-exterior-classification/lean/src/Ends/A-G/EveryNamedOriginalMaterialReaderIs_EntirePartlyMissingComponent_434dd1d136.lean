import C30RSeatEndsTheSameActualTwoSignedMaterialArmsAndObserverNormalizedPositiveMiddleProduceOneEntireNamedPhysicalTubeOverTheirOriginalCompactComponentR2
import C30RSeatEndsTheAlreadyUnifiedOriginalPositiveNormalTubeReadsEveryIncidentOldPhysicalAngularPatchOnItsEntireGermNotJustTheFiniteSelectedSubcover
open Set Filter Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
def ActualUniformNamedTubeWithAllItsPhysicalReaderGerms {H:ClassificationInput (M:=M) (S:=S)}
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
        (∀n:Ω,0<n.1→n.1<ε→0<n.2→n.2<ε→
          (∀y:↥c.val,f (n,y)∈H.outside) ∧ ∀i∈F,∀y∈K' i,f (n,y)=J (reader i) (n,y)) ∧
        ∀j y,y∈D j→∀ᶠ z:Ω×↥c.val in 𝓝 (0,y),0<z.1.1→0<z.1.2→f z=J j z

theorem the_already_constructed_original_normal_tube_on_the_whole_partly_missing_component_has_the_actual_physical_germ_of_each_and_every_original_open_reader_including_its_entire_material_middle
    {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
    (U:Set (edgeOf R.sectionSet))(uo:IsOpen U)(b:U→H.originalPhysicalSeparatedDoubleSurface)(bc:Continuous b)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
    (K V:Bool→Set (edgeOf R.sectionSet))(T a:ℝ)(A:Bool→Set ↥c.val)(W:Set ↥c.val)
    (ao:∀s,IsOpen (A s))(av:∀s,closure (A s)⊆Subtype.val ⁻¹' V s)(sep:Disjoint (closure (A true)) (closure (A false)))
    (wo:IsOpen W)(wu:closure W⊆Subtype.val ⁻¹' U)
    (tube:ActualUniformNamedPhysicalNormalTube R c P k U b B h K V T a A W):
    ActualUniformNamedTubeWithAllItsPhysicalReaderGerms R c P k U b B h K V T a A W:=by
  classical
  let E:=edgeOf R.sectionSet;let C:=↥c.val
  let ι:C→E:=Subtype.val
  obtain ⟨Uread,write,ar,reader,F,K',ε,f,ep,kc,cover,phys⟩:=tube
  have data(s:Bool):IsCompact (K s) ∧ K s⊆V s ∧ IsOpen (V s) ∧ (∀y∈V s,y.val.point∈(if s then H.Hplus else H.Hminus)) ∧ V s⊆c.val ∧ ∀t y,y∈V s→P t y∈V s:=by
    obtain ⟨p,q,r,t,v,i,_⟩:=ar s; exact ⟨p,q,r,t,v,i⟩
  let vc:=fun s=>(data s).2.2.2.2.1
  let inv:=fun s=>(data s).2.2.2.2.2
  let w:=fun (s:Bool)(x:V s)=>(⟨x.val,vc s x.property⟩:C)
  let seam:=fun s=>(w s) ⁻¹' (closure (A s)∩closure W)
  have arm(s:Bool):ActualNamedRegisteredOriginalArmWithAllPhysicalFlights R P k U b s (V s) (inv s) T a B h (seam s) (Uread s) (write s):=by
    obtain ⟨_,_,_,_,_,_,n⟩:=ar s;exact n
  have raw(s:Bool):
      (∀i j y,y∈Uread s i→y∈Uread s j→∀ᶠ z:Ω×↥(V s) in 𝓝 (0,y),0<z.1.1→0<z.1.2→write s i z=write s j z) ∧
      (∀i y,y∈seam s→y∈Uread s i→∀ᶠ z:Ω×↥(V s) in 𝓝 (0,y),∀hy:z.2.val∈U,0<z.1.1→0<z.1.2→
        let m:=b ⟨z.2.val,hy⟩
        write s i z=H.actualExpBase (m.val.point,z.1.1 • (B m).gaugedOutgoing (h m)+z.1.2 • (B m).gaugedIncoming (h m))):=by
    obtain ⟨ch,man,W',Bt,g,N,pv,cost,moves,geo,own,corr,named,chart⟩:=arm s
    letI :ChartedSpace Ω ↥(V s):=ch
    letI :IsManifold 𝓘(ℝ,Ω) ∞ ↥(V s):=man
    obtain ⟨D,L,v,lc,sub,cv,pos,off,mat,wn,xn,op,doc,ov,ag⟩:=named
    rw [←wn,←xn]
    exact ⟨ov,ag⟩
  let J:=partialMaterialMiddleFlight R c U b B h
  have ic:Continuous ι:=continuous_subtype_val
  have av₀(s:Bool):A s⊆ι ⁻¹' V s:=subset_closure.trans (av s)
  have wu₀:W⊆ι ⁻¹' U:=subset_closure.trans wu
  refine ⟨Uread,write,ar,reader,F,K',ε,f,ep,kc,cover,phys,?_⟩
  apply a_fixed_uniform_physical_tube_with_compatible_native_readers_has_the_germ_of_every_incident_original_reader _ _ ?_ reader F K' ε ep f (fun i=>(kc i).2) cover (fun v a b c d=>(phys v a b c d).2)
  apply compatible_original_material_arm_and_middle_readers_agree_on_every_incident_positive_germ_in_the_original_component ι ic V (fun s=>(data s).2.2.1) A ao av₀ (sep.mono subset_closure subset_closure) W wo Uread write J (fun s=>(raw s).1)
  intro s i y ya yw hy
  let p:V s:=⟨ι y,av₀ s ya⟩
  have ps:p∈seam s:=⟨subset_closure ya,subset_closure yw⟩
  let lift:=originalMaterialOpenLift ι (V s) i
  have lc:Tendsto lift (𝓝 y) (𝓝 p):=originalMaterialOpenLift_tendsto ι ic _ (data s).2.2.1 i y p.property
  have cs:Tendsto (Prod.snd:Ω×C→C) (𝓝 (0,y)) (𝓝 y):=continuous_snd.continuousAt
  have tc:Tendsto (fun z:Ω×C=>(z.1,lift z.2)) (𝓝 (0,y)) (𝓝 (0,p)):=(show Tendsto (Prod.fst:Ω×C→Ω) (𝓝 (0,y)) (𝓝 0) from continuous_fst.continuousAt).prodMk_nhds (lc.comp cs)
  have stay:∀ᶠ z:Ω×C in 𝓝 (0,y),z.2∈A s ∧ z.2∈W:=cs.eventually (((ao s).inter wo).mem_nhds ⟨ya,yw⟩)
  filter_upwards [tc.eventually ((raw s).2 i p ps hy),stay] with z eq hz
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
#print axioms EMClassification.C30RSeatEnds.the_already_constructed_original_normal_tube_on_the_whole_partly_missing_component_has_the_actual_physical_germ_of_each_and_every_original_open_reader_including_its_entire_material_middle
