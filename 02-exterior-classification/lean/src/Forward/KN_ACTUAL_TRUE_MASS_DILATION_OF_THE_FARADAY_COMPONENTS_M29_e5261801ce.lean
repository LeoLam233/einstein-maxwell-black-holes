import integration_tod3.RecoveryActualRoundFieldRecognition
import TOD2_FORWARD_KN_ACTUAL_DIMENSIONFUL_PARAMETERS_AND_GLOBAL_BL_RADIUS_FROM_THE_ORIGINAL_ROUND_CONE_M26

/-! Literal change of mass units in the recognized rotating inverse.
Timelike and radial columns both scale by M; angles are fixed. The
metric has weight two and the complex Maxwell form weight one in
these columns. Thus the one phase used on the original Maxwell pair
can be restored without an independent sign or radial normalization. -/
namespace EMClassification.Tod3.Recovery
open Inverse
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def knActualDimensionalPolarVelocity (M:ℝ) (v:V4):V4:=![M*v 0,M*v 1,v 2,v 3]

theorem kn_actual_reinstating_mass_on_the_actual_round_inverse_has_the_correct_full_spacetime_and_Maxwell_weights
    (M Δ r a c s β:ℝ) (m:0<M) (dp:0<Δ) (rp:0<r) (v w:V4) :
    let J:=knActualDimensionalPolarVelocity M
    knMetric (M^2*Δ) (M*r) (M*a) c s (J v) (J w)=M^2*knMetric Δ r a c s v w ∧
      ((M*β:ℝ):ℂ)*(knU (M*r) (M*a) c)^2*knWedges (M*r) (M*a) s (J v) (J w)=
        (M:ℂ)*((β:ℂ)*(knU r a c)^2*knWedges r a s v w) := by
  intro J
  have sig:sigmaQ (M*r) (M*a) c=M^2*sigmaQ r a c:=by unfold sigmaQ;ring
  have s0:sigmaQ r a c≠0:=by
    unfold sigmaQ
    positivity
  have eta (z:V4):η (M*a) s (J z)=M*η a s z:=by simp [η,J,knActualDimensionalPolarVelocity];ring
  have xi (z:V4):ξ (M*r) (M*a) (J z)=M^2*ξ r a z:=by simp [ξ,J,knActualDimensionalPolarVelocity];ring
  have jm (z:V4):(J z) 1=M*z 1 ∧ (J z) 2=z 2:=⟨rfl,rfl⟩
  have wedge:knWedges (M*r) (M*a) s (J v) (J w)=(M:ℂ)^2*knWedges r a s v w:=by
    unfold knWedges wedgeEval
    dsimp only
    rw [eta,eta,xi,xi,(jm v).1,(jm w).1,(jm v).2,(jm w).2]
    push_cast
    ring
  have Z:Complex.mk (M*r) ((M*a)*c)=(M:ℂ)*Complex.mk r (a*c):=by
    apply Complex.ext
    · simp
    · simp; ring
  have cm:(M:ℂ)≠0:=by exact_mod_cast m.ne'
  refine ⟨?_,?_⟩
  · unfold knMetric
    rw [eta,eta,xi,xi,sig,(jm v).1,(jm w).1,(jm v).2,(jm w).2]
    field_simp [m.ne',s0,dp.ne']
  · rw [wedge,knU,Z,mul_inv_rev]
    change _=(M:ℂ)*((β:ℂ)*((Complex.mk r (a*c))⁻¹)^2*knWedges r a s v w)
    push_cast
    field_simp [cm]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_reinstating_mass_on_the_actual_round_inverse_has_the_correct_full_spacetime_and_Maxwell_weights
