import C30RSeatEndsEveryActualClosedInnerSwitchPointHasItsGenuineSignedPageRatioInOneFixedCompactTimeZeroWindowAndShrinksIntoTheOriginalPhysicalNormalRoomR2
import C30RSeatEndsEveryRealCanonicalClosedSwitchOfTheSameGenuineCofinalDegenerateHorizonHasOneUniformRadiusForTheTrueGraphPressuresAndBothPhysicalPowerBarrierMeanCurvatureSignsR2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod4 Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

/-- The physical signed time is arbitrary.  It selects the angular launch
point of the original chart, not an assumed compact range of orbit times.
The other angular chart continues to label the selfsame signed shell point. -/
theorem the_original_charged_extreme_signed_switch_has_a_true_scaled_preimage_above_every_spatial_point_and_every_real_physical_time_in_its_own_moving_angular_room
 {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
 (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(ε σ g ξ T:ℝ)(ep:0<ε)(sg:σ^2=1)(gp:0<g)
 (lo:g*(ε/4)≤|ξ|)(hi:|ξ|≤g*(3*ε/4))
 (P:StationaryFlow C)(θ:OpenPartialHomeomorph C Ω)(old k:C)
 (lk:P.eval (σ*T) old∈(chartAt Ω k).source):
 let r:=c30rTod5NativeSignedAffineRadius false ε g ξ
 let d:ℝ:=if ξ<0 then -1 else 1
 let β:=chartAt Ω k (P.eval (σ*T) old)
 let c:=c30rTod5CanonicalTravelSlots
 let z:=c.symm (σ*ε*T,r/ε,β)
 let h:=actualChargedExtremeSignedSwitchInverse L σ d g ε P θ k
 (axisRead 1 z,chargedGaussianAngleProjection z)=(r/ε,β) ∧
 (c z).1=σ*ε*T ∧ (c z).2.1∈Icc (1/2:ℝ) 1 ∧ ε*(c z).2.1=r ∧ 0<r ∧
 P.eval (-(c z).1/ε) ((chartAt Ω k).symm (c z).2.2)=old ∧
 actualAxisRepack (h z)=(T,L (ξ,θ old)) ∧ d^2=1:=by
 intro r d β c z h
 have slots:c z=(σ*ε*T,r/ε,β):=c.apply_symm_apply _
 have recoil:P.eval (-(σ*T)) ((chartAt Ω k).symm β)=old:=by
   rw [(chartAt Ω k).left_inv lk,←P.add,neg_add_cancel,P.zero]
 have tt:σ*(σ*ε*T)/ε=T:=by
   calc σ*(σ*ε*T)/ε = (σ^2)*(ε*T)/ε := by ring
        _ = T := by rw [sg,one_mul];field_simp
 have nt: -(σ*ε*T)/ε=-(σ*T):=by field_simp [ep.ne'] <;> ring
 have range:=a_point_of_the_installed_two_sided_closed_inner_band_has_its_exact_scaled_ratio_in_the_single_compact_test_window_and_recovers_its_literal_signed_radius ε g ξ ep gp lo hi
 obtain ⟨_,_,_,_,_,recover,bounds,rp⟩:=range
 have axis:(originalClosedPowerAxisPoint (r/ε)) 1=r/ε:=(the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.2.2 _).2.1
 change d*g*ε*((originalClosedPowerAxisPoint (r/ε)) 1-1/4)=ξ at recover
 rw [axis] at recover
 have rz:r/ε∈Icc (1/2:ℝ) 1:=⟨(le_div_iff₀ ep).2 (by linarith only [bounds.1]),(div_le_iff₀ ep).2 (by linarith only [bounds.2])⟩
 have price:(axisRead 1 z,chargedGaussianAngleProjection z)=(r/ε,β):= by
   change (c z).2=(r/ε,β);rw [slots]
 refine ⟨price,congrArg Prod.fst slots,?_,?_,rp,?_,?_,?_⟩
 · rw [slots];exact rz
 · rw [slots];change ε*(r/ε)=r;field_simp
 · rw [slots];change P.eval (-(σ*ε*T)/ε) ((chartAt Ω k).symm β)=old
   rw [nt];exact recoil
 · change actualAxisRepack (actualAxisRepack.symm (σ*(c z).1/ε,L (d*g*ε*((c z).2.1-1/4),θ (P.eval (-(σ*(σ*(c z).1/ε))) ((chartAt Ω k).symm (c z).2.2)))))=_
   rw [actualAxisRepack.apply_symm_apply,slots];change (σ*(σ*ε*T)/ε,L (d*g*ε*(r/ε-1/4),θ (P.eval (-(σ*(σ*(σ*ε*T)/ε))) ((chartAt Ω k).symm β))))=_
   rw [tt,recover,recoil]
 · dsimp only [d];split <;> norm_num
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_charged_extreme_signed_switch_has_a_true_scaled_preimage_above_every_spatial_point_and_every_real_physical_time_in_its_own_moving_angular_room
