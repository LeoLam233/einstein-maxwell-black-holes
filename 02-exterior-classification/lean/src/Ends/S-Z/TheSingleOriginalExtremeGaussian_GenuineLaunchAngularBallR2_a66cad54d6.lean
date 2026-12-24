import C30RSeatEndsTheActualMaterialFlowOnItsOriginalChargedAngularPlanePreservesTheWeightedDivergenceIdentityAfterMultiplyingByAnySmoothTrueOrbitInvariantR3
import C30RSeatEndsTheActualRankOneSharpScreenHasExactlyItsOriginalAngularAreaTimesTheCanonicalDilatonDividedByTheSameStationaryDenominatorR2
namespace EMClassification.C30RSeatEnds
open WedgeEdge Tod3.StationaryRicci Tod3.StationaryPrimitive
open Set Filter Topology Function ClassificationInput Tod4 Tod3.ChartCovariance
open scoped Manifold Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,Ω)


/-- These are the actual coefficients of the positive physical screen in
its own native measured angular room.  Positivity of the determinant is
used together with, not instead of, the positive first pivot. -/
theorem the_same_two_true_angular_pivots_of_the_original_charged_Gaussian_screen_supply_its_symmetric_positive_bilinear_form_and_its_exact_native_area
 {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}{i:C}(A:OriginalNativeChargedHorizonRoom H j i)
 (owns:originalNativeHorizonRoomReadsOnePhysicalPositiveScreen A)(z:Ω)(live:z∈Metric.ball (chartAt Ω i i) A.d):
 let v:=chargedGaussianAngleInjection z
 let g:=originalChargedAngularGram A.A v
 (∀u w:Ω,g u w=g w u) ∧ (∀u:Ω,u≠0→0<g u u) ∧
 Real.sqrt (originalSharpAngularGramDet g)=actualNHScreenDensity A.A.a A.A.b A.A.c v:=by
 intro v g
 have phys:v∈originalChargedGaussianWrittenRoom A.δ A.O:=by
   have h:actualSingleNullCollarRead v=(0,0,z):=by ext <;>simp [v,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
   rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,h]
   have d₀:0<A.δ:=A.positive.1.trans_le A.width
   exact ⟨⟨neg_lt_zero.mpr d₀,d₀⟩,mem_univ _,A.ball (Metric.ball_subset_closedBall live)⟩
 obtain ⟨aa,dd⟩:=owns.2.2.2.2.2 v phys
 let α:=A.A.a v
 let β:=A.A.b v
 let δ:=A.A.c v
 change 0<α at aa;change 0<α*δ-β^2 at dd
 have wr(u w:Ω):g u w=α*u.1*w.1+β*(u.1*w.2+u.2*w.1)+δ*u.2*w.2:=by
   rw [show g=originalChargedAngularGram A.A v from rfl,originalChargedAngularGram_apply];rfl
 refine ⟨fun u w=>by rw [wr,wr];ring,?_,?_⟩
 · intro u u₀
   rw [wr]
   by_cases s:u.2=0
   · have ne:u.1≠0:=by intro he;apply u₀;exact Prod.ext he s
     simpa only [s,mul_zero,zero_mul,add_zero,zero_add,mul_assoc,←pow_two,zero_pow (by decide : 2 ≠ 0)] using mul_pos aa (sq_pos_of_ne_zero ne)
   · apply (mul_pos_iff_of_pos_left aa).mp
     nlinarith only [mul_pos dd (sq_pos_of_ne_zero s),sq_nonneg (α*u.1+β*u.2)]
 · simp [g,originalSharpAngularGramDet,originalChargedAngularGram_apply,chargedTrueScreenG,actualNHScreenDensity,gncScreenDet,pow_two]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_two_true_angular_pivots_of_the_original_charged_Gaussian_screen_supply_its_symmetric_positive_bilinear_form_and_its_exact_native_area
