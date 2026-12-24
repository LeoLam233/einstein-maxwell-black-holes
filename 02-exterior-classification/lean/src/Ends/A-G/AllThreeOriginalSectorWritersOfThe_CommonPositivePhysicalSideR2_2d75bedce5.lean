import C30RSeatEndsTheActuallyRegisteredOrdinaryArmInTheMeasuredOriginalCountingBodyHasTheTrueFourDimensionalInverseInItsOwnTwoNormalVariablesAndTheSameMeasuredAngleR3
import C30RSeatEndsOnTheEntireRegisteredMiddleOfTheOriginalCountingBodyTheActualTwoNormalMaterialWriterOwnsItsSmoothFourDimensionalInverseAtEveryPointOfOneGenuineOpenRoomR2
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

private theorem sideTransfer {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
 (w:C)(f g:Ω×C→M)
 (eq:∀ᶠ z:Ω×C in 𝓝 (0,w),0<z.1.1→0<z.1.2→f z=g z)
 (reg:∀ᶠ z:Ω×C in 𝓝 (0,w),0<z.1.1→0<z.1.2→∃K:OpenPartialHomeomorph (Ω×C) M,
    z∈K.source ∧ g=ᶠ[𝓝 z] K ∧ ContMDiffAt L STModel ∞ g z ∧ ContMDiffAt STModel L ∞ K.symm (g z)):
 ∀ᶠ z:Ω×C in 𝓝 (0,w),0<z.1.1→0<z.1.2→∃K:OpenPartialHomeomorph (Ω×C) M,
    z∈K.source ∧ f=ᶠ[𝓝 z] K ∧ ContMDiffAt L STModel ∞ f z ∧ ContMDiffAt STModel L ∞ K.symm (f z):=by
 filter_upwards [eventually_eventually_nhds.mpr eq,reg] with z e s
 intro p q
 have pos:IsOpen {u:Ω×C|0<u.1.1 ∧ 0<u.1.2}:=(isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
    (isOpen_lt continuous_const (continuous_snd.comp continuous_fst))
 have same:f=ᶠ[𝓝 z]g:=by
   filter_upwards [e,pos.mem_nhds (show z∈{u:Ω×C|0<u.1.1 ∧ 0<u.1.2} from ⟨p,q⟩)] with y h hpos
   exact h hpos.1 hpos.2
 obtain ⟨K,m,rd,fd,bk⟩:=s p q
 exact ⟨K,m,same.trans rd,fd.congr_of_eventuallyEq same,same.self_of_nhds.symm ▸ bk⟩

/-- Each positive-side chart is the original event writer on its own named
room, both for past and future ordinary arms and for the genuinely attained
material middle.  The common normal reweighting is still the one used in G. -/
theorem the_positive_normal_square_of_the_same_glued_mixed_reference_is_locally_written_by_true_two_sided_smooth_spacetime_charts_on_all_three_of_its_actual_regions
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 [ChartedSpace Ω (edgeOf R.sectionSet)][IsManifold I₂ ∞ (edgeOf R.sectionSet)]
 (c:edgeComponents R.sectionSet)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
 (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(T a:ℝ)(F:StationaryFlow ↥c.val)(G:Ω×↥c.val→M)
 (co:IsOpen c.val)
 (ordinary:∀s:Bool,∀y:edgeOf R.sectionSet,y.val.point∈(if s then H.Hplus else H.Hminus)→witnessedPhysicalAngularReader (fun z:edgeOf R.sectionSet=>z.val.point) y):
 let C:=↥c.val;let room:TopologicalSpace.Opens (edgeOf R.sectionSet):=⟨c.val,co⟩
 letI:ChartedSpace Ω C:=inferInstanceAs (ChartedSpace Ω room)
 OriginalMeasuredPartialSectorReaders R c P k U b B T a F G →
 (∃tag:C→H.originalPhysicalSeparatedDoubleSurface,∀y:C,∀hy:y.val∈U,tag y=b ⟨y.val,hy⟩ ∧ MaterialRoomAt tag y ∧ witnessedPhysicalAngularReader (fun z:C=>(tag z).val.point) y) →
 ∃(g:Ω×C→M)(w:C→ℝ),ContMDiff I₂ RModel ∞ w ∧ G=(fun z:Ω×C=>g (trueNormalFibreMove (Real.exp (-w z.2)) z.1,z.2)) ∧
 ∀y:C,∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→∃K:OpenPartialHomeomorph (Ω×C) M,
    z∈K.source ∧ g=ᶠ[𝓝 z] K ∧ ContMDiffAt L STModel ∞ g z ∧ ContMDiffAt STModel L ∞ K.symm (g z):=by
 classical
 intro C room
 letI:ChartedSpace Ω C:=inferInstanceAs (ChartedSpace Ω room)
 letI:IsManifold I₂ ∞ C:=inferInstanceAs (IsManifold I₂ ∞ room)
 rintro ⟨A,V,W,h,body,sides,wo,wu,cover,hp,kc,kr,legs,Ur,write,arms,g,w,ws,views,identify⟩ ⟨tag,tagged⟩
 refine ⟨g,w,ws,identify,?_⟩
 let iv:=fun y:C=>y.val
 let mid:=partialMaterialMiddleFlight R c U b B h
 have arm(s:Bool)(y:C)(ay:y∈A s):
    ∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→∃K:OpenPartialHomeomorph (Ω×C) M,
    z∈K.source ∧ g=ᶠ[𝓝 z] K ∧ ContMDiffAt L STModel ∞ g z ∧ ContMDiffAt STModel L ∞ K.symm (g z):=by
   obtain ⟨vo,correct,vc,inv,reg⟩:=arms s
   have vy:y.val∈V s:=(sides s).2 (subset_closure ay)
   let i:↥(V s):=⟨y.val,vy⟩
   let key:OriginalMixedNormalPatchIndex V:=some ⟨s,i⟩
   obtain ⟨rms,rread⟩:=the_actual_registered_arm_event_keeps_its_positive_normal_spacetime_inverse_when_read_in_the_measured_atlas_of_the_identical_original_component R P k U b s (V s) vo inv T a B h _ (Ur s) (write s) reg (fun x=>ordinary s x.val (correct x.val x.property)) c co vc
   have mem:y∈originalMixedNormalPatchRoom iv A W V Ur key:=by
     refine ⟨ay,?_⟩
     change originalMaterialOpenLift iv (V s) i y∈Ur s i
     rw [originalMaterialOpenLift_val iv (V s) i y vy]
     exact (rms i).2
   exact sideTransfer y g (originalMixedNormalPatchEvent iv V write mid key) (views key y mem) (rread y vy)
 intro y
 rcases cover (mem_univ y) with py|my|wy
 · exact arm true y py
 · exact arm false y my
 · have inside:∀z∈W,z.val∈U:=fun z hz=>wu (subset_closure hz)
   have obs:∀z∈W,SameOriginalMaterialObserverLegReading H B h (tag z):=by
     intro z hz
     exact legs _ ((kr _).mpr ⟨z,subset_closure hz,inside z hz,(tagged z (inside z hz)).1.symm⟩)
   have read:=the_original_physical_middle_event_writer_of_the_same_marked_partial_component_is_smooth_in_both_directions_on_a_true_open_four_dimensional_neighbourhood_of_the_mark R c U b B h tag W wo inside tagged obs y wy
   apply sideTransfer y g mid (views none y wy)
   filter_upwards [read] with z hz
   exact fun _ _=>hz
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_positive_normal_square_of_the_same_glued_mixed_reference_is_locally_written_by_true_two_sided_smooth_spacetime_charts_on_all_three_of_its_actual_regions
