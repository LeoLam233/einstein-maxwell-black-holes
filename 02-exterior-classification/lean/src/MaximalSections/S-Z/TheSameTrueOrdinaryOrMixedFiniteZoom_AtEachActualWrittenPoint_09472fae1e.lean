import C30RTod5TheSameOriginalFiniteCorotatingSectionSuppliesItsBoundedSmoothRoofAndExactOldOrbitOnEveryTrueZoomR3
import C30RTod5TheActualOrdinaryPositiveGravityStationaryClockKeepsItsPreciseTwoNormalRatioAndItsOwnTrueBoostAtEveryRealTime
import C30RSeatEndsTheOriginalRetainedPhysicalPointOfEitherMixedWedgeHasItsOwnOpenUncutFermiRoomAtItsActualRadiusAndEveryTimeWithTheGenuineMarkedOrbitAndStationaryFirstRowR2

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

theorem c30rTod5_both_actual_normal_units_and_the_fixed_material_angle_are_the_true_four_slots_of_the_cofinal_positive_zoom
    (μ ν κ ε:ℝ)(y:Ω)(z:E):
    let r:=c30rTod5FiniteZoomMaterialRadius ε z
    let t:=axisRead 0 z
    let θ:=c30rTod5FiniteZoomMaterialAngle y ε z
    let X:=c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
    X 0=(r*μ)*Real.exp (κ*t) ∧ X 1=(r*ν)*Real.exp (-(κ*t)) ∧ (X 2,X 3)=θ:=by
  intro r t θ X
  constructor
  · simp [X,r,t,c30rTod5FiniteZoomMaterialRadius,c30rTod5LiftArmScreen,
      actualTwoRatioRindlerShape,eAxis,axisRead] <;> ring
  constructor
  · simp [X,r,t,c30rTod5FiniteZoomMaterialRadius,c30rTod5LiftArmScreen,
      actualTwoRatioRindlerShape,eAxis,axisRead] <;> ring
  · apply Prod.ext <;> simp [X,θ,c30rTod5FiniteZoomMaterialAngle,c30rTod5LiftArmScreen,
      actualTwoRatioRindlerShape,eAxis,axisRead]

/-- No small-angle assumption is put on the trajectory, only that its
*receiving* angle belongs to the actual chart. Ordinary reciprocal
normal units and the old clock orientation are kept literal. -/
theorem c30rTod5_the_literal_ordinary_gaussian_zoom_reads_the_same_rebased_orbit_and_clock_at_every_point_of_its_actual_positive_window
    [ChartedSpace Ω C]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(e:OpenPartialHomeomorph Q (ℝ×C))
    (J:ℝ→ℝ×C→M)(P:StationaryFlow C)(κ σ l η ε:ℝ)(kp:0<κ)(ss:σ^2=1)
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,H.flow.eval t (J r v)=J r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=
      J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))
    (i:C)(y:Ω)(z:E):
    let a:=chartAt Ω i
    let μ:=Real.sqrt (κ/2)
    let r:=c30rTod5FiniteZoomMaterialRadius ε z
    let t:=axisRead 0 z
    let m:=c30rTod5FiniteZoomMaterialAngle y ε z
    let Z:=c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ μ⁻¹ κ z
    0<r → l< -Real.log r → (κ/2)*r^2<η → m∈a.target →
    actualArmSpacetimeRead J κ i Z=
      (N.product (σ*t,e.symm (-Real.log r,P.eval (-t) (a.symm m)))).val:=by
  intro a μ r t m Z rp late small room
  let θ:=P.eval (-t) (a.symm m)
  have twice:σ*(σ*t)=t:=by linear_combination t*ss
  have back:P.eval (σ*(σ*t)) θ=a.symm m:=by
    rw [twice];dsimp only [θ];rw [←P.add,add_neg_cancel,P.zero]
  have near:P.eval (σ*(σ*t)) θ∈a.source:=by rw [back];exact a.map_target room
  have actual:=(c30rTod5_the_ordinary_positive_terminal_uses_its_actual_two_fixed_normal_ratios_at_every_original_clock_value
    N e J P κ kp σ l η flight event i r rp small late (σ*t) θ near).2.2
  let W:=c30rTod5CanonicalTravelSlots.symm ((r*μ)*Real.exp (κ*(σ*(σ*t))),
    (r*μ⁻¹)*Real.exp (-(κ*(σ*(σ*t)))),a (P.eval (σ*(σ*t)) θ))
  change (N.product (σ*t,e.symm (-Real.log r,θ))).val=actualArmSpacetimeRead J κ i W at actual
  obtain ⟨a1,b1,θ1⟩:=c30rTod5_both_actual_normal_units_and_the_fixed_material_angle_are_the_true_four_slots_of_the_cofinal_positive_zoom
    μ μ⁻¹ κ ε y z
  have same:W=Z:=by
    apply c30rTod5CanonicalTravelSlots.injective
    rw [c30rTod5CanonicalTravelSlots.apply_symm_apply]
    change ((r*μ)*Real.exp (κ*(σ*(σ*t))),(r*μ⁻¹)*Real.exp (-(κ*(σ*(σ*t)))),a (P.eval (σ*(σ*t)) θ))=(Z 0,Z 1,(Z 2,Z 3))
    rw [back,twice,a.right_inv room,a1,b1,θ1]
  rw [same] at actual
  exact actual.symm

/-- Whole attained and partly missing ends use the same marked receiving
read. Only positive physical points occur, even when the corner is
virtual. -/
theorem c30rTod5_the_literal_mixed_normal_zoom_reads_the_same_marked_orbit_and_clock_at_every_point_of_its_actual_positive_window
    {D:Type*}[TopologicalSpace D]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(e:OpenPartialHomeomorph Q (ℝ×C))
    (mark:C≃ₜD)(J:Ω×D→M)(κ η l ε:ℝ)(P:StationaryFlow C)
    (flight:∀r∈Ioo (0:ℝ) η,∀t w,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (J ((r,r),mark w))=J ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t w)))
    (event:∀s>l,∀w,(N.product (0,e.symm (s,w))).val=J ((Real.exp (-s),Real.exp (-s)),mark w))
    (i:D)(A:OriginalCountedPhysicalRindlerPatch H J κ i)(y:Ω)(z:E):
    let a:=mark.toOpenPartialHomeomorph.trans A.θ
    let r:=c30rTod5FiniteZoomMaterialRadius ε z
    let t:=axisRead 0 z
    let m:=c30rTod5FiniteZoomMaterialAngle y ε z
    let Z:=c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape 1 1 κ z
    r∈Ioo 0 η → l< -Real.log r → (r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η →
    Z∈A.O →
    A.X Z=(N.product (t,e.symm (-Real.log r,P.eval (-t) (a.symm m)))).val:=by
  intro a r t m Z rp late wedge live
  let θ:=P.eval (-t) (a.symm m)
  obtain ⟨a1,b1,θ1⟩:=c30rTod5_both_actual_normal_units_and_the_fixed_material_angle_are_the_true_four_slots_of_the_cofinal_positive_zoom
    1 1 κ ε y z
  have a2:Z 0=r*Real.exp (κ*t):=by simpa only [mul_one] using a1
  have b2:Z 1=r*Real.exp (-(κ*t)):=by simpa only [mul_one] using b1
  have back:mark (P.eval t θ)=A.θ.symm m:=by
    dsimp only [θ];rw [←P.add,add_neg_cancel,P.zero];exact mark.apply_symm_apply _
  have zero:(N.product (0,e.symm (-Real.log r,θ))).val=J ((r,r),mark θ):=by
    rw [event _ late,neg_neg,Real.exp_log rp.1]
  obtain ⟨_,_,actual,_,_⟩:=A.positive_room Z live
    (a2.symm ▸ mul_pos rp.1 (Real.exp_pos _)) (b2.symm ▸ mul_pos rp.1 (Real.exp_pos _))
  rw [a2,b2,θ1] at actual
  change A.X Z=(N.product (t,e.symm (-Real.log r,θ))).val
  rw [N.flow,zero,flight _ rp _ _ wedge,back]
  exact actual

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_literal_ordinary_gaussian_zoom_reads_the_same_rebased_orbit_and_clock_at_every_point_of_its_actual_positive_window
#print axioms EMClassification.Tod4.c30rTod5_the_literal_mixed_normal_zoom_reads_the_same_marked_orbit_and_clock_at_every_point_of_its_actual_positive_window
