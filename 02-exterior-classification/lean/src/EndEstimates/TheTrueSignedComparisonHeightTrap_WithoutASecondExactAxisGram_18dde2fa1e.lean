import C30RTod6ActualNativeConvexJetAndItsPDER3
import C30RTod6TheActualPuncturedLimitOnBothPositiveGravityNullRulersProducesItsOwnFullSignedPressureAndLipschitzRoomAtAnyAngularFootWithoutASeamDerivative
import C30RTod6TheTwoActualPhysicalNullRulersCarryTheJointClosedEndpointSharpMetricItsOriginalReflectionAndItsOwnPositiveFieldIntoTheRegularPDERoomAtOnce

namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "V"=>SpaceModel
local notation "E"=>SpaceTimeModel
local notation "P"=>Icc (0:ℝ) 1

private def meridian (x:V)(a:ℝ):ActualGraphFullJet:=(x,(0,a • endUnitAxis 0))

private theorem trueNormalAxis (i j:Ix3):(endUnitAxis i) j=if j=i then 1 else 0:=by
 rw [endUnitAxis_basis]
 simp [EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,eq_comm]

/-- A merely trapped true graph has its *literal* written jet in this
compact meridian segment, even before it is known to be C1 on the seam. -/
private theorem actualTrappedSeamJet (u:V→ℝ)(x:V)(hx:x 0=0)(k:ℝ)(hk:0≤k)
 (tr:∀ᶠ y in 𝓝 x,|u y|≤k*|y 0|):
 ∃a∈Icc (-k) k,actualGraphFullJetDisplay u x=meridian x a:=by
 obtain ⟨zero,bd⟩:=c30rTod5_the_actual_odd_regular_faces_own_linear_trapping_pays_its_actual_written_slope_at_the_original_zero_plane u x hx k hk tr
 let a:=fderiv ℝ u x (endUnitAxis 0)
 have ha:|a|≤k:=by simpa [a,trueNormalAxis] using bd (endUnitAxis 0)
 have dz(i:Ix3)(nz:i≠0):fderiv ℝ u x (endUnitAxis i)=0:=by
   have h:=bd (endUnitAxis i)
   rw [trueNormalAxis,if_neg (Ne.symm nz),abs_zero,mul_zero] at h
   exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
 have slot(i:Ix3):(actualGraphFullJetDisplay u x).2.2 i=fderiv ℝ u x (endUnitAxis i):=by
   rw [endUnitAxis_basis];rfl
 refine ⟨a,abs_le.mp ha,Prod.ext rfl (Prod.ext zero ?_)⟩
 apply PiLp.ext;intro i
 change (actualGraphFullJetDisplay u x).2.2 i=(a • endUnitAxis 0) i
 rw [slot]
 change fderiv ℝ u x (endUnitAxis i)=a*((endUnitAxis 0) i)
 rw [trueNormalAxis]
 by_cases eq:i=0
 · subst i;rw [if_pos rfl,mul_one]
 · rw [if_neg eq,mul_zero,dz i eq]

/-- Use the real chamber once in the same writer. The single angular
neighborhood and strict pressure floor work for the entire interval of
physical deformations, every allowed choice of the two independent rulers,
and all trapped half-graph limits; a new exact normal form at every angle
is not an extra boundary condition. -/
theorem c30rTod6_the_actual_positive_gravity_signed_chamber_itself_pays_a_common_native_pressure_floor_for_the_true_trapped_jet_at_every_nearby_seam_point_of_the_physical_parameter_family
 (Q:ℝ→Cov2)(U:Opens E)(z:V)
 (room:c30rTod6NativeFullCoefficientChamber Q (actualAxisRepack.symm (0,z)) U)
 (reflection:∀s∈P,actualGraphFaceMetricPull (Q s)=Q s)
 (lo hi k:ℝ)(lp:0<lo)(lh:lo≤hi)(kn:0≤k)(kt:k<1):
 ∃δ>0,∃r>0,∀q∈ball z r,q 0=0→∀u:V→ℝ,(∀ᶠ y in 𝓝 q,|u y|≤k*|y 0|)→
 ∀s∈P,∀μ∈Icc lo hi,∀ν∈Icc lo hi,
 δ<actualGraphNativeFullJetPressure (actualCoordinatePull (c30rTod6PhysicalNullRelabel μ ν) (Q s))
   (actualGraphFullJetDisplay u q):=by
 classical
 obtain ⟨δ,dp,O,_,center,price⟩:=room lo hi k lp lh kn kt
 let F:ℝ×V→ActualGraphFullJet:=fun y=>meridian y.2 y.1
 have fc:Continuous F:=continuous_snd.prodMk (continuous_const.prodMk (continuous_fst.smul continuous_const))
 have foot:(Icc (-k) k)×ˢ({z}:Set V)⊆F ⁻¹' (O:Set ActualGraphFullJet):=by
   rintro ⟨a,q⟩ ⟨ha,hq⟩
   have e:q=z:=hq
   subst q
   apply center
   · rfl
   · change a*((endUnitAxis 0) 1)=0
     rw [trueNormalAxis,if_neg (by decide : (1:Ix3)≠0),mul_zero]
   · change a*((endUnitAxis 0) 2)=0
     rw [trueNormalAxis,if_neg (by decide : (2:Ix3)≠0),mul_zero]
   · change |a*((endUnitAxis 0) 0)|≤k
     rw [trueNormalAxis,if_pos rfl,mul_one];exact abs_le.mpr ha
 obtain ⟨V₁,V₂,_,vo,base,here,loc⟩:=generalized_tube_lemma isCompact_Icc isCompact_singleton (O.isOpen.preimage fc) foot
 obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp (vo.mem_nhds (here (mem_singleton z)))
 refine ⟨δ,dp,r,rp,?_⟩
 intro q hq hq₀ u tr s hs μ hm ν hn
 obtain ⟨a,ha,jet⟩:=actualTrappedSeamJet u q hq₀ k kn tr
 have inRoom:meridian q a∈O:=loc (show (a,q)∈V₁×ˢV₂ from ⟨base ha,sub hq⟩)
 obtain ⟨_,id,_⟩:=c30rTod6_the_actual_oppositely_reflected_physical_metric_in_both_original_null_rulers_has_one_unmodified_signed_regular_pullback μ ν (Q s) (reflection s hs)
 rw [jet,id]
 exact (price s hs μ hm ν hn).2.1 _ inRoom

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_positive_gravity_signed_chamber_itself_pays_a_common_native_pressure_floor_for_the_true_trapped_jet_at_every_nearby_seam_point_of_the_physical_parameter_family
