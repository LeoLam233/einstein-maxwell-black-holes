import C30RSeatEndsTheChosenOpenGaussianWritersOfAnOriginalMissingArmArePhysicallyContinuousAtEveryTrueNearbyPositivePairAndOriginalAngularLabelR2
import C30RSeatEndsTheActualProperDegreeSectionHasItsBalancedWholePartlyMissingNormalReferenceAndTheLiteralProductRadiusRootOfItsSamePhysicalSectionOnEveryNamedFiniteOrdinaryArm
open Set Filter Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
private theorem continuous_of_the_same_physical_positive_germ {C Z:Type*}[TopologicalSpace C][TopologicalSpace Z]
    (f a:Ω×C→Z)(y:C)
    (r:∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→f z=a z)
    (c:∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→ContinuousAt a z):
    ∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→ContinuousAt f z:=by
  filter_upwards [eventually_eventually_nhds.mpr r,c] with z er ec
  intro pos pos'
  have h₁:∀ᶠ x:Ω×C in 𝓝 z,0<x.1.1:=(isOpen_Ioi.preimage (continuous_fst.comp continuous_fst)).mem_nhds pos
  have h₂:∀ᶠ x:Ω×C in 𝓝 z,0<x.1.2:=(isOpen_Ioi.preimage (continuous_snd.comp continuous_fst)).mem_nhds pos'
  apply (ec pos pos').congr_of_eventuallyEq
  filter_upwards [er,h₁,h₂] with x eq p q
  exact eq p q

theorem the_actual_joint_open_readers_on_the_two_material_arms_and_the_original_positive_middle_make_the_single_glued_normal_tube_physically_continuous_at_every_nearby_positive_event_of_each_label
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    (U:Set (edgeOf R.sectionSet))(uo:IsOpen U)(b:U→H.originalPhysicalSeparatedDoubleSurface)(bc:Continuous b)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
    (V:Bool→Set (edgeOf R.sectionSet))(A:Bool→Set ↥c.val)(W:Set ↥c.val)
    (vo:∀s,IsOpen (V s))(av:∀s,A s⊆Subtype.val ⁻¹' V s)(wu:W⊆Subtype.val ⁻¹' U)(wo:IsOpen W)
    (cov:(univ:Set ↥c.val)⊆A true ∪(A false∪W))
    (D:∀s:Bool,↥(V s)→Set ↥(V s))(write:∀s:Bool,↥(V s)→Ω×↥(V s)→M)
    (arms:∀s:Bool,∀i:V s,i∈D s i ∧ ∀ᶠ z:Ω×V s in 𝓝 (0,i),0<z.1.1→0<z.1.2→ContinuousAt (write s i) z)
    (L:Set H.originalPhysicalSeparatedDoubleSurface)
    (inside:∀y:↥c.val,∀hy:y∈W,b ⟨y.val,wu hy⟩∈L)
    (middle:let q:=fun m:H.originalPhysicalSeparatedDoubleSurface=>m.val.point
      let phase:=originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m))
      let J:=fun z:ℝ×ℝ×H.originalPhysicalSeparatedDoubleSurface=>H.actualExpBase (phase z.2.2 z.1 z.2.1)
      ∃η>0,∀m∈L,∀a b:ℝ,|a|<η→|b|<η→MaterialRoomAt J (a,b,m))
    (f:Ω×↥c.val→M)
    (views:∀j y,y∈originalMixedNormalPatchRoom Subtype.val A W V D j→∀ᶠ z:Ω×↥c.val in 𝓝 (0,y),0<z.1.1→0<z.1.2→f z=originalMixedNormalPatchEvent Subtype.val V write (partialMaterialMiddleFlight R c U b B h) j z):
    ∀y:↥c.val,∀ᶠ z:Ω×↥c.val in 𝓝 (0,y),0<z.1.1→0<z.1.2→ContinuousAt f z:=by
  classical
  let C:=↥c.val
  have arm(s:Bool)(y:C)(inA:y∈A s):∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→ContinuousAt f z:=by
    let i:V s:=⟨y.val,av s inA⟩
    let lift:=originalMaterialOpenLift (C:=C) Subtype.val (V s) i
    let G:=fun z:Ω×C=>(z.1,lift z.2)
    have L0:lift y=i:=originalMaterialOpenLift_val _ _ _ _ i.property
    have LT(x:C)(hx:x.val∈V s):ContinuousAt lift x:=by
      change Tendsto lift (𝓝 x) (𝓝 (lift x))
      rw [show lift x=⟨x.val,hx⟩ from originalMaterialOpenLift_val _ _ _ _ hx]
      exact originalMaterialOpenLift_tendsto Subtype.val continuous_subtype_val _ (vo s) i x hx
    have GC(z:Ω×C)(hz:z.2.val∈V s):ContinuousAt G z:=continuousAt_fst.prodMk ((LT z.2 hz).comp (f:=Prod.snd) continuousAt_snd)
    have tz:Tendsto G (𝓝 (0,y)) (𝓝 (0,i)):=by simpa only [G,L0] using (GC (0,y) i.property).tendsto
    let j:OriginalMixedNormalPatchIndex V:=some ⟨s,i⟩
    have jr:y∈originalMixedNormalPatchRoom Subtype.val A W V D j:=by
      refine ⟨inA,?_⟩
      change lift y∈D s i
      rw [L0];exact (arms s i).1
    apply continuous_of_the_same_physical_positive_germ f ((write s i)∘G) y (views j y jr)
    have near:∀ᶠ z:Ω×C in 𝓝 (0,y),z.2.val∈V s:=((vo s).preimage (continuous_subtype_val.comp continuous_snd)).mem_nhds i.property
    filter_upwards [tz.eventually (arms s i).2,near] with z raw good
    intro pos pos'
    exact (raw pos pos').comp (f:=G) (GC z good)
  intro y
  rcases cov (mem_univ y) with plus | minus | wm
  · exact arm true y plus
  · exact arm false y minus
  let j:OriginalMixedNormalPatchIndex V:=none
  apply continuous_of_the_same_physical_positive_germ f (partialMaterialMiddleFlight R c U b B h) y (views j y wm)
  let X:=H.originalPhysicalSeparatedDoubleSurface
  let q:=fun m:X=>m.val.point
  let ph:=originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m))
  let J:=fun z:ℝ×ℝ×X=>H.actualExpBase (ph z.2.2 z.1 z.2.1)
  obtain ⟨η,ep,box⟩:=middle
  let i:U:=⟨y.val,wu wm⟩
  let lift:=originalMaterialOpenLift (C:=C) Subtype.val U i
  let RD:=fun z:Ω×C=>(z.1.1,z.1.2,b (lift z.2))
  have lc(x:C)(hx:x∈W):ContinuousAt lift x:=by
    change Tendsto lift (𝓝 x) (𝓝 (lift x))
    rw [show lift x=⟨x.val,wu hx⟩ from originalMaterialOpenLift_val (C:=C) Subtype.val U i _ (show _∈U from wu hx)]
    exact originalMaterialOpenLift_tendsto Subtype.val continuous_subtype_val _ uo i x (wu hx)
  have RDC(z:Ω×C)(hx:z.2∈W):ContinuousAt RD z:=(continuousAt_fst.comp (f:=Prod.fst) continuousAt_fst).prodMk
    ((continuousAt_snd.comp (f:=Prod.fst) continuousAt_fst).prodMk (bc.continuousAt.comp (f:=fun u:Ω×C=>lift u.2) ((lc _ hx).comp (f:=Prod.snd) continuousAt_snd)))
  have agree(z:Ω×C)(hx:z.2∈W):partialMaterialMiddleFlight R c U b B h z=J (RD z):=by
    have hxU:z.2.val∈U:=wu hx
    simp only [partialMaterialMiddleFlight,dif_pos hxU,RD,lift,originalMaterialOpenLift_val (C:=C) Subtype.val U i _ hxU]
    rfl
  let D₀:Set Ω:=(Ioo (-η) η)×ˢ(Ioo (-η) η)
  have zero:(0:Ω)∈D₀:=⟨⟨neg_lt_zero.mpr ep,ep⟩,⟨neg_lt_zero.mpr ep,ep⟩⟩
  have near:∀ᶠ z:Ω×C in 𝓝 (0,y),z.1∈D₀ ∧ z.2∈W:=((isOpen_Ioo.prod isOpen_Ioo).prod wo).mem_nhds (show (0,y)∈D₀×ˢW from ⟨zero,wm⟩)
  filter_upwards [near] with z good
  intro _ _
  have pt:b (lift z.2)∈L:=by rw [show lift z.2=⟨z.2.val,wu good.2⟩ from originalMaterialOpenLift_val (C:=C) Subtype.val U i z.2 (show z.2.val∈U from wu good.2)]; exact inside z.2 good.2
  obtain ⟨e,es,eq⟩:=box _ pt z.1.1 z.1.2 (abs_lt.mpr good.1.1) (abs_lt.mpr good.1.2)
  have jc:ContinuousAt J (RD z):=(e.continuousAt es).congr_of_eventuallyEq eq
  apply (jc.comp (f:=RD) (RDC z good.2)).congr_of_eventuallyEq
  filter_upwards [(wo.preimage (continuous_snd (X:=Ω))).mem_nhds good.2] with w hw
  exact agree w hw
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_joint_open_readers_on_the_two_material_arms_and_the_original_positive_middle_make_the_single_glued_normal_tube_physically_continuous_at_every_nearby_positive_event_of_each_label
