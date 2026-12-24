import C30RTod5TheLiteralFiniteNormalAndAngularZoomReadsTheSameOriginalTimeInItsRegularSignedPhysicalRoomR3
import C30RTod6OnOneActualPositiveEndSectorEveryTrueBaseUnitNormalOnEachSufficientlyShortFixedPhysicalSphereHasSmallLapseOnAllSufficientlyLateCompactMaximalFillings

/-! These are two descriptions of the SAME actual positive finite
meridian used in the original observer root: the unnormalized
regular hyperbolic meridian, and the raw two-null writer of the
normalized roof. The affine angular recentering and both independent
positive normal units are kept in the identity. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "R" => (ℝ×Ω)

theorem c30rTod2_the_original_affine_meridian_radius_and_both_angles_are_exactly_recovered_from_its_own_normalized_positions
    (ε : ℝ) (pos : 0<ε) (y : Ω) (p : R) :
    let v := c30rTod6TrueNormalizedPositiveMeridianLinear ε (p-(0,y))
    (ε*v 0,(y.1+ε*v 1,y.2+ε*v 2))=p := by
  intro v
  obtain ⟨r,x,z⟩ := p
  apply Prod.ext
  · change ε*v 0=r
    simp [v,c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply,endUnitAxis,pos.ne',
      mul_assoc,mul_comm,mul_left_comm] <;> field_simp <;> ring
  · apply Prod.ext
    · change y.1+ε*v 1=x
      simp [v,c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply,endUnitAxis,pos.ne',
        mul_assoc,mul_comm,mul_left_comm] <;> field_simp <;> ring
    · change y.2+ε*v 2=z
      simp [v,c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply,endUnitAxis,pos.ne',
        mul_assoc,mul_comm,mul_left_comm] <;> field_simp <;> ring

theorem c30rTod2_the_same_hyperbolic_material_meridian_and_normalized_roof_write_all_four_identical_raw_original_coordinates
    (ε μ ν κ : ℝ) (ep : 0<ε) (kp : 0<κ) (y : Ω) (h : V→ℝ) :
    let C := fun a : R=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (a-(0,y))
    let β := fun a : R=>κ*h (C a)
    let g := fun a : R=>actualAxisRepack.symm (c30rTod6MovingTrueRindlerTime β a,
      c30rTod6ActualRegularAngularPoint (c30rTod6MovingTrueRindlerSpace β a))
    ∀ a : R,
      c30rTod6PhysicalNullRelabel μ ν (g a)=
        c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ (actualAxisRepack.symm (h (C a),C a)) := by
  intro C β g a
  let v := C a
  let j := actualAxisRepack.symm (h v,v)
  let P := c30rTod6MovingTrueRindlerSpace β a
  have A := c30rTod2_the_original_affine_meridian_radius_and_both_angles_are_exactly_recovered_from_its_own_normalized_positions ε ep y a
  have ra : ε*v 0=a.1 := congrArg Prod.fst A
  have ang : (y.1+ε*v 1,y.2+ε*v 2)=a.2 := congrArg Prod.snd A
  have a₁ : y.1+ε*v 1=a.2.1 := congrArg Prod.fst ang
  have a₂ : y.2+ε*v 2=a.2.2 := congrArg Prod.snd ang
  have z1 : (g a) 1=a.1*Real.cosh (β a) := by
    change (c30rTod6ActualRegularAngularPoint P) 0=_
    simp [P,c30rTod6MovingTrueRindlerSpace,c30rTod6ActualRegularAngularPoint,endUnitAxis]
  have z2 : (g a) 2=a.2.1 := by
    change (c30rTod6ActualRegularAngularPoint P) 1=_
    simp [P,c30rTod6MovingTrueRindlerSpace,c30rTod6ActualRegularAngularPoint,endUnitAxis]
  have z3 : (g a) 3=a.2.2 := by
    change (c30rTod6ActualRegularAngularPoint P) 2=_
    simp [P,c30rTod6MovingTrueRindlerSpace,c30rTod6ActualRegularAngularPoint,endUnitAxis]
  have regular : g a=c30rTod5ActualRegularPositiveFiniteZoom κ ε y j := by
    apply c30rTod5CanonicalTravelSlots.injective
    rw [c30rTod5ActualRegularPositiveFiniteZoom,ContinuousLinearEquiv.apply_symm_apply]
    change ((g a) 0,(g a) 1,(g a) 2,(g a) 3)=
      (ε*v 0*Real.sinh (β a),ε*v 0*Real.cosh (β a),y.1+ε*v 1,y.2+ε*v 2)
    rw [ra,a₁,a₂,z1,z2,z3]
    rfl
  rw [regular]
  exact (c30rTod5_the_true_signed_finite_zoom_reads_both_original_null_units_and_its_actual_regular_clock_on_the_whole_positive_ratio_room μ ν κ ε kp ep y).2.1 j

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_original_affine_meridian_radius_and_both_angles_are_exactly_recovered_from_its_own_normalized_positions
#print axioms EMClassification.Tod4.c30rTod2_the_same_hyperbolic_material_meridian_and_normalized_roof_write_all_four_identical_raw_original_coordinates