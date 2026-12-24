import C30RSeatEndsInEveryGenuineAngularReadOfOneGaussianArmItsOriginalContinuousStationaryTimeIsTheSmoothSignedBoostAndActualAngularActionOnBothNormalAxesR3
import C30RSeatEndsTheSmoothJointLocalMaterialExpressionOfTheTrueStationaryActionDifferentiatesToItsOwnSignedGeneratorAndReadsThePhysicalKillingVectorOnEveryActualEndEventR2
import C30RSeatEndsAnyActualSignedTwoAxisMaterialReadingOfTheOriginalStationaryMetricFieldAndGeneratorExtendsAllThreeLiteralErnstPotentialsAcrossItsPossiblyMissingCornerWithoutBoundaryTracesR3
namespace EMClassification.C30RSeatEnds
open Set Filter Topology Function ClassificationInput Tod3.RestHarmonic
open scoped Manifold ContDiff Topology Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

/-- For the actual Fermi chart already used by a specified arm, the boost and angular
motion are read from the *same* Gaussian J on the original positive wedge. The
primitive choices are the actual ADM ones, in both raw and exponential coordinates.
The center need not belong to spacetime. -/
theorem the_one_normal_exponential_writer_of_the_original_physical_arm_preserves_all_three_true_signed_potentials_at_its_possibly_virtual_center
 (H:ClassificationInput (M:=M) (S:=S)){t₀:ℝ}(D:RestActualOriginalPhysicalEndReceipt H t₀)
 (J:ℝ→ℝ×C→M)(up:Bool)(κ T:ℝ)(kp:κ≠0)(P:ℝ×C→C)
 (ps:ContMDiff (RModel.prod PC) PC ∞ P)(id₀:∀y,P (0,y)=y)
 (i:C)(N:ActualNativeGaussianFermiWriter H J κ T i)(V:Set E)(vo:IsOpen V)(vp:nativeArmOriginalCenter i∈V)
 (action:∀x∈V,0<x 0→0<x 1→∀s,J (κ*x 0*x 1/2) (Real.log (x 0)/κ+s,P (s,(chartAt Y i).symm (x 2,x 3)))=
   H.flow.eval (orientedStationaryTime up s) (actualArmSpacetimeRead J κ i x)):
 let p:=nativeArmOriginalCenter i;let X:=actualArmSpacetimeRead J κ i
 ∃(O U:Set E)(A B Ψ:E→ℝ),IsOpen O ∧ p∈O ∧ IsOpen U ∧ p∈U ∧ U⊆N.U ∧
   ContDiffOn ℝ ∞ A O ∧ ContDiffOn ℝ ∞ B O ∧ ContDiffOn ℝ ∞ Ψ O ∧
   (∀x∈O,0<x 0→0<x 1→A x=D.electric (X x) ∧ B x=D.magnetic (X x) ∧ Ψ x=D.twist (X x)) ∧
   ContDiffOn ℝ ∞ (A∘N.e) U ∧ ContDiffOn ℝ ∞ (B∘N.e) U ∧ ContDiffOn ℝ ∞ (Ψ∘N.e) U ∧
   ∀x∈U,0<x 0→0<x 1→A (N.e x)=D.electric (X (N.e x)) ∧ B (N.e x)=D.magnetic (X (N.e x)) ∧ Ψ (N.e x)=D.twist (X (N.e x)):=by
 intro p X
 let e:=chartAt Y i
 let O:Set E:=((N.O:Set E)∩V)∩(fun z:E=>(z 2,z 3))⁻¹' e.target
 have oo:IsOpen O:=(N.O.isOpen.inter vo).inter (e.open_target.preimage ((axisRead 2).continuous.prodMk (axisRead 3).continuous))
 have plane:(p 2,p 3)=e i:=by
   ext <;> simp [p,nativeArmOriginalCenter,e,eAxis]
 have po:p∈O:=⟨⟨N.center,vp⟩,by change (p 2,p 3)∈e.target;rw [plane];exact e.map_source (mem_chart_source Y i)⟩
 have z₀:p 0=0:=by simp [p,nativeArmOriginalCenter,eAxis]
 have z₁:p 1=0:=by simp [p,nativeArmOriginalCenter,eAxis]
 let A:=originalSignedAngularBoostInTheTrueMaterialPlane up κ P i
 let Q:Set E:={x|x∈O ∧ 0<x 0 ∧ 0<x 1}
 have boost(x:E)(hx:x∈O):=the_two_real_normal_axes_and_the_actual_angular_motion_give_a_smooth_stationary_action_on_the_whole_signed_arm_room_and_the_identical_original_flow_on_its_positive_part H J up κ kp P ps id₀ i x hx.2
 have raw(x:E)(hx:x∈Q):=N.raw x hx.1.1.1 hx.2.1 hx.2.2
 obtain ⟨ts,read⟩:=the_true_stationary_action_of_a_material_end_pays_the_entire_smooth_written_generator_without_postulating_a_signed_continuation_of_the_physical_vector
   H X A O Q (fun x hx=>(boost x hx).1) (fun x hx=>hx.1) (fun x hx=>(raw x hx).1.1)
     (fun x hx=>(boost x hx.1).2.1) (fun x hx=>(boost x hx.1).2.2 hx.2.1 hx.2.2 (action x hx.1.1.2 hx.2.1 hx.2.2))
 obtain ⟨U,f,g,h,uo,pu,_,fs,gs,hs,price⟩:=the_original_ernst_potentials_on_the_whole_actual_positive_quadrant_extend_across_its_true_material_origin_even_if_that_origin_is_not_a_spacetime_event
   H D X O oo p po z₀ z₁ N.G N.F _ (fun i j=>(N.differentiable i j).1.mono (fun _ hx=>hx.1.1))
     (fun i j=>(N.differentiable i j).2.mono (fun _ hx=>hx.1.1)) ts (fun x hx=>N.negative x hx.1.1)
     (by intro x hx a b;have hq:x∈Q:=⟨hx,a,b⟩
         exact ⟨(raw x hq).1.1,(raw x hq).2.1,(raw x hq).2.2.1,(raw x hq).2.2.2,read x hq⟩)
 let Z:Set E:=(N.U:Set E)∩N.e⁻¹' U
 have zo:IsOpen Z:=N.regular.continuousOn.isOpen_inter_preimage N.U.isOpen uo
 have pz:p∈Z:=⟨N.zero,show N.e p∈U from N.base.symm ▸ pu⟩
 have nz:Z⊆(N.U:Set E):=fun _ hx=>hx.1
 have toU:MapsTo N.e Z U:=fun _ hx=>hx.2
 exact ⟨U,Z,f,g,h,uo,pu,zo,pz,nz,fs,gs,hs,price,fs.comp (N.regular.mono nz) toU,
   gs.comp (N.regular.mono nz) toU,hs.comp (N.regular.mono nz) toU,by
     intro x hx a b
     have ab:=((N.properties _ hx.1).2.1).2 ⟨a,b⟩
     exact price _ hx.2 ab.1 ab.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_one_normal_exponential_writer_of_the_original_physical_arm_preserves_all_three_true_signed_potentials_at_its_possibly_virtual_center
