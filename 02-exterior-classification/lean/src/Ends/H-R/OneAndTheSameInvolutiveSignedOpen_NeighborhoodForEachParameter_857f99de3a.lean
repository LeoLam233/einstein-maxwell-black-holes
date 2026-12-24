import C30RSeatEndsTheGenuineOpenPositiveQuadrantOfOneFinitePhysicalFaceSufficesForASmoothAmbientReflectionEvenWhenTheCornerIsOnlyTheLimitOfItsTrueHorizonReceiversR4
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix TopologicalSpace Tod4 WedgeEdge Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
/-- The apartment is fixed by the original room and the involution before
the individual physical parameter or tensor is supplied. Smoothness here
is smoothness in the actual four coordinates for each tensor. -/
theorem one_fixed_open_symmetric_physical_room_about_the_true_or_virtual_corner_keeps_every_original_positive_wedge_return_field_with_all_its_own_smooth_spacetime_slots (O:Opens E)(p:E)(pO:p∈O)(axis:actualGraphNormalRadius p=0):
 ∃U:Opens E,p∈U ∧ (U:Set E)⊆O ∧ MapsTo actualFaceReflectLinear U U ∧
 ∀(G:Cov2)(a:ℝ),1<a→∀(A:E→L[ℝ]E),
 (∀i,A (actualFaceAmbientAxis i)=actualFaceBoostScalar a i • actualFaceAmbientAxis i)→
 (∀x∈O,actualGraphNormalRadius x=0→A x=x)→
 (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O)→
 (∀x∈O,actualGraphNormalRadius x=0→∀i j,∀ᶠ z in 𝓝 x,0<z 0→0<z 1→
 G z i j=actualFaceBoostScalar a i*actualFaceBoostScalar a j*G (A z) i j)→
 (∀i j,ContDiffOn ℝ ∞ (fun z=>actualFaceNullBlendedMetric G z i j) U) ∧
 actualGraphFaceMetricPull (actualFaceNullBlendedMetric G)=actualFaceNullBlendedMetric G ∧
 ∀z∈U,0≤z 0→0≤z 1→actualFaceNullBlendedMetric G z=G z:=by
 classical
 let J:=actualFaceReflectLinear
 let U:=O ⊓ (⟨J ⁻¹' O,O.isOpen.preimage J.continuous⟩:Opens E)
 refine ⟨U,⟨pO,?_⟩,fun _ h=>h.1,?_,?_⟩
 · change J p∈O;rw [show J p=p from actualFaceReflectLinear_fixes_axis p axis];exact pO
 · intro z h
   refine ⟨h.2,?_⟩
   change actualFaceReflectLinear (actualFaceReflectLinear z)∈O
   rw [actualFaceReflectLinear_involutive];exact h.1
 · intro G a ap A cols fixed sm ret
   let B:=actualFaceNullBlendedMetric G
   have localAxis(z:E)(hz:z∈U)(az:actualGraphNormalRadius z=0):=
     every_true_signed_four_tensor_with_its_actual_discrete_return_only_on_the_original_open_positive_wedge_has_a_smooth_exactly_reflection_invariant_extension_agreeing_on_the_entire_closed_physical_quadrant G O z a hz.1 az ap A cols fixed sm ret
   refine ⟨?_,actualFaceNullBlendedMetric_invariant G,?_⟩
   · intro i j z hz
     by_cases az:actualGraphNormalRadius z=0
     · obtain ⟨r,rp,_,smooth,_,_⟩:=localAxis z hz az
       exact ((smooth i j).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self rp))).contDiffWithinAt
     · have pos:0<actualGraphNormalRadius z:=lt_of_le_of_ne (by exact Real.sqrt_nonneg _) (Ne.symm az)
       have cs:=actualFaceNullAngularSwitch_smoothOn_positive.contDiffAt (actualFacePositiveNormalSet.isOpen.mem_nhds (show z∈actualFacePositiveNormalSet from pos))
       have gs:ContDiffAt ℝ ∞ (fun w=>G w i j) z:=(sm i j).contDiffAt (O.isOpen.mem_nhds hz.1)
       have js:ContDiffAt ℝ ∞ (fun w=>G (J w) i j) z:=((sm i j).contDiffAt (O.isOpen.mem_nhds hz.2)).comp z J.contDiff.contDiffAt
       have pull:ContDiffAt ℝ ∞ (fun w=>actualGraphFaceMetricPull G w i j) z:=by
         have eq:(fun w=>actualGraphFaceMetricPull G w i j)=(fun w=>actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*G (J w) i j):=by
           funext w;rw [show J w=actualGraphSpacetimeFaceReflect w from actualFaceReflectLinear_reads_same w];rfl
         rw [eq];exact contDiffAt_const.mul js
       exact (pull.add (cs.mul (gs.sub pull))).contDiffWithinAt
   · intro z hz z0 z1
     by_cases az:actualGraphNormalRadius z=0
     · obtain ⟨r,rp,_,_,_,read⟩:=localAxis z hz az
       exact read z (Metric.mem_closedBall_self rp.le) z0 z1
     · exact actualFaceNullBlendedMetric_same_closed_wedge G z z0 z1 (fun h=>False.elim (az h))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_fixed_open_symmetric_physical_room_about_the_true_or_virtual_corner_keeps_every_original_positive_wedge_return_field_with_all_its_own_smooth_spacetime_slots
