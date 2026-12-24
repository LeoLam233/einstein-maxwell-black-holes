import C30RSeatEndsEveryPhysicalWriterInAnActuallyRegisteredOrdinaryArmRetainsItsOwnMeasuredCutAndBothSmoothSpacetimeDirectionsOnItsEntirePositiveMaterialGerm
import C30RSeatEndsTheActualGluedAngularGaugeOfAnOriginalPartlyMissingTubeIsSmoothInTheVerySameNativeMeasuredSectionAtlasUsingItsRealOrdinaryAndReachedReaders
import C30RSeatEndsTheVerySamePartlyMissingCountedPhysicalTubeOfTheOriginalDegreeSectionHasASmoothBalancedGaugeInItsActualMeasuredAtlasAndTheTwoArmsAndGenuineNormalMiddleOfItsOwnSpacetimeWriter
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
local notation "Ω" => RealAnglePlane
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "L" => (ModelWithCorners.prod I₂ I₂)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

theorem the_actual_registered_arm_event_keeps_its_positive_normal_spacetime_inverse_when_read_in_the_measured_atlas_of_the_identical_original_component
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 [ChartedSpace Ω (edgeOf R.sectionSet)][IsManifold I₂ ∞ (edgeOf R.sectionSet)]
 (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
 (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
 (up:Bool)(V:Set (edgeOf R.sectionSet))(vo:IsOpen V)(inv:∀t y,y∈V→P t y∈V)(T a:ℝ)
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
 (seam:Set ↥V)(Ur:↥V→Set ↥V)(write:↥V→Ω×↥V→M)
 (reg:ActualNamedRegisteredOriginalArmWithAllPhysicalFlights R P k U b up V inv T a B h seam Ur write)
 (ord:∀v:↥V,witnessedPhysicalAngularReader (fun z:edgeOf R.sectionSet=>z.val.point) v.val)
 (c:edgeComponents R.sectionSet)(co:IsOpen c.val)(vc:V⊆c.val):
 let C:=↥c.val;let domain:TopologicalSpace.Opens (edgeOf R.sectionSet):=⟨c.val,co⟩
 letI:ChartedSpace Ω C:=inferInstanceAs (ChartedSpace Ω domain)
 (∀i,IsOpen (Ur i) ∧ i∈Ur i) ∧
 ∀y:C,∀hy:y.val∈V,let i:↥V:=⟨y.val,hy⟩;let read:=originalMaterialOpenLift (Subtype.val:C→_) V i
 let F:=fun z:Ω×C=>write i (z.1,read z.2)
 ∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→
  ∃A:OpenPartialHomeomorph (Ω×C) M,z∈A.source ∧ F=ᶠ[𝓝 z] A ∧ ContMDiffAt L STModel ∞ F z ∧ ContMDiffAt STModel L ∞ A.symm (F z):=by
 classical
 intro C domain
 letI:ChartedSpace Ω C:=inferInstanceAs (ChartedSpace Ω domain)
 letI:IsManifold I₂ ∞ C:=inferInstanceAs (IsManifold I₂ ∞ domain)
 obtain ⟨ch,man,ss,pos,J,D,v,vs,vp,rms,_,whole⟩:=each_named_registered_physical_arm_carries_the_true_smooth_cut_and_the_positive_four_dimensional_inverse_of_the_identical_corrected_event_writer R P k U b up V inv T a B h seam Ur write reg
 letI:ChartedSpace Ω ↥V:=ch
 letI:IsManifold I₂ ∞ ↥V:=man
 refine ⟨rms,?_⟩
 intro y hy i read F
 let E:=edgeOf R.sectionSet
 letI:Nonempty ↥V:=⟨i⟩
 let iv:=fun z:C=>(z.val:E)
 let ν:=fun z:↥V=>(⟨z.val,vc z.property⟩:C)
 let K:=vo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:↥V→E)
 have ks:K.source=univ:=vo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _
 have kv(z:↥V):K z=z.val:=congrFun (vo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply _) z
 have kr(z:↥V):K.symm z.val=z:=by rw [←kv z];exact K.left_inv (ks.symm ▸ mem_univ z)
 have smooth(z:↥V):ContMDiffAt I₂ I₂ ∞ K z ∧ ContMDiffAt I₂ I₂ ∞ K.symm z.val:=
   the_genuine_ordinary_angular_immersion_of_either_original_arm_has_both_native_changes_to_the_same_measured_cut_reader R V vo z (ord z) (ss z) (pos z)
 have isc:ContMDiff I₂ I₂ ∞ iv:=contMDiff_subtype_val (U:=domain)
 have ns:ContMDiff I₂ I₂ ∞ ν:=by
   apply (ContMDiff.subtypeVal_comp_iff (I:=I₂) (I':=I₂) domain ν).mp
   intro z
   have same:(Subtype.val:C→E)∘ν=ᶠ[𝓝 z] K:=Eventually.of_forall (fun w=>(kv w).symm)
   exact (smooth z).1.congr_of_eventuallyEq same
 let O:Set C:=iv ⁻¹' V
 have oo:IsOpen O:=vo.preimage continuous_subtype_val
 have r₁(z:C)(hz:z∈O):read z=(⟨z.val,hz⟩:V):=originalMaterialOpenLift_val iv V i z hz
 have r₂(z:↥V):ν z∈O:=z.property
 have rn(z:↥V):read (ν z)=z:=r₁ (ν z) z.property
 have nr(z:C)(hz:z∈O):ν (read z)=z:=by rw [r₁ z hz]
 have rs(z:C)(hz:z∈O):ContMDiffAt I₂ I₂ ∞ read z:=by
   let j:↥V:=⟨z.val,hz⟩
   have sd:=((smooth j).2).comp z (isc z)
   apply sd.congr_of_eventuallyEq
   filter_upwards [oo.mem_nhds hz] with w hw
   change read w=K.symm w.val
   exact (r₁ w hw).trans ((kr ⟨w.val,hw⟩).symm)
 let Sx:OpenPartialHomeomorph C ↥V:=
   {toFun:=read,invFun:=ν,source:=O,target:=univ,map_source':=fun z hz=>mem_univ _,map_target':=fun z _=>r₂ z,
    left_inv':=nr,right_inv':=fun z _=>rn z,open_source:=oo,open_target:=isOpen_univ,
    continuousOn_toFun:=fun z hz=>(rs z hz).continuousAt.continuousWithinAt,continuousOn_invFun:=ns.continuous.continuousOn}
 let X:=(OpenPartialHomeomorph.refl Ω).prod Sx
 have x0:X ((0:Ω),y)=(0,i):=Prod.ext rfl (r₁ y hy)
 have x0s:((0:Ω),y)∈X.source:=⟨trivial,hy⟩
 have tr:Tendsto X (𝓝 ((0:Ω),y)) (𝓝 (0,i)):=x0 ▸ (X.continuousAt x0s).tendsto
 filter_upwards [tr.eventually (whole i),X.open_source.mem_nhds x0s] with z wz zx
 intro a b
 obtain ⟨K₁,kin,kread,fs,bk⟩:=wz a b
 have xS:ContMDiffAt L L ∞ X z:=by
   have rr:ContMDiffAt I₂ I₂ ∞ read z.2:=rs z.2 zx.2
   have src:ContMDiffAt L I₂ ∞ (read∘Prod.snd) z:=rr.comp z contMDiffAt_snd
   exact contMDiffAt_fst.prodMk src
 have xb:ContMDiff L L ∞ X.symm:=contMDiff_fst.prodMk (ns.comp contMDiff_snd)
 have eg:F z=K₁ (X z):=kread.self_of_nhds
 refine ⟨X.trans K₁,⟨zx,kin⟩,xS.continuousAt.tendsto.eventually kread,fs.comp z xS,?_⟩
 have outer:ContMDiffAt L L ∞ X.symm (K₁.symm (F z)):=xb _
 exact outer.comp (F z) bk
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_registered_arm_event_keeps_its_positive_normal_spacetime_inverse_when_read_in_the_measured_atlas_of_the_identical_original_component
