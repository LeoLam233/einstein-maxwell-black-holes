import C30RTod5ThePositivePhysicalDoubleNormalPairHasItsExactSmoothClockAndRadiusAsOneOriginalPolarCoordinateRoomR3
import C30RTod5BothCountedMixedTypesSupplyTheirOwnIntrinsicRindlerCapDataAtTheirVerySameActualTemporalZeroSectionR2

namespace EMClassification.Tod4
open Set Function Filter Topology
open C30RSeatEnds Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The whole physical positive pair already belongs to the very same
diagonal orbit. Thus the same mixed cap's motion extends to all
real times on the actual positive portion, even without a corner
event or a return-time assumption. -/
theorem c30rTod5_the_same_actual_diagonal_flight_produces_true_two_normal_stationary_transport_on_every_pair_of_positive_rooms
    (H:ClassificationInput (M:=M) (S:=S)){C:Type*}[TopologicalSpace C]
    (G:Ω×C→M)(P:StationaryFlow C)(κ η:ℝ)(kp:0<κ)(ηp:0<η)
    (diagonal:∀r∈Ioo (0:ℝ) η,∀s y,(r*Real.exp (κ*s),r*Real.exp (-(κ*s)))∈truePositiveNormalSquare η→
      H.flow.eval s (G ((r,r),y))=G ((r*Real.exp (κ*s),r*Real.exp (-(κ*s))),P.eval s y)) :
    ∀s p,p∈truePositiveNormalSquare η→∀y,
      clockedOriginalNormalMove κ s p∈truePositiveNormalSquare η→
      H.flow.eval s (G (p,y))=G (clockedOriginalNormalMove κ s p,P.eval s y):=by
  intro s p pp y ps
  let R:=c30rTod5ActualPositiveNormalPolarRoom κ kp
  have pp':p∈R.target:=⟨pp.1.1,pp.2.1⟩
  let r:ℝ:=(R.symm p).1
  let t:ℝ:=(R.symm p).2
  have rr:r∈Ioo (0:ℝ) η:=by
    change Real.sqrt (p.1*p.2)∈Ioo (0:ℝ) η
    exact ⟨Real.sqrt_pos.mpr (mul_pos pp.1.1 pp.2.1),
      (Real.sqrt_lt' ηp).2 (by rw [pow_two];exact mul_lt_mul'' pp.1.2 pp.2.2 pp.1.1.le pp.2.1.le)⟩
  have pair:(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))=p:=R.right_inv pp'
  have pair':(r*Real.exp (κ*(s+t)),r*Real.exp (-(κ*(s+t))))=clockedOriginalNormalMove κ s p:=by
    rw [←pair]
    change (r*Real.exp (κ*(s+t)),r*Real.exp (-(κ*(s+t))))=
      (Real.exp (κ*s)*(r*Real.exp (κ*t)), Real.exp (-(κ*s))*(r*Real.exp (-(κ*t))))
    rw [mul_add,neg_add,Real.exp_add,Real.exp_add]
    congr 1 <;> ring
  let y₀:=P.eval (-t) y
  have yb:P.eval t y₀=y:=by dsimp [y₀]; rw [←P.add,add_neg_cancel,P.zero]
  have ya:P.eval (s+t) y₀=P.eval s y:=by rw [P.add,yb]
  have xt:=diagonal r rr t y₀ (pair.symm ▸ pp)
  have xs:=diagonal r rr (s+t) y₀ (pair'.symm ▸ ps)
  calc
    H.flow.eval s (G (p,y))=H.flow.eval s (H.flow.eval t (G ((r,r),y₀))):=
      congrArg (H.flow.eval s) (by simpa only [pair,yb] using xt.symm)
    _=H.flow.eval (s+t) (G ((r,r),y₀)):=(H.flow.add s t _).symm
    _=G (clockedOriginalNormalMove κ s p,P.eval s y):=by simpa only [pair',ya] using xs
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_diagonal_flight_produces_true_two_normal_stationary_transport_on_every_pair_of_positive_rooms
