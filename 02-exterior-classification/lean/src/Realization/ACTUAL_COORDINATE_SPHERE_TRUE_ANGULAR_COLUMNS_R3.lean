import CLASSIFICATION_TARGET_G_R2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The two columns in the target's literal polar integral are true
ordinary derivatives in its original Euclidean sphere labels.
Their cross product is sin θ times the outward unit direction. -/
namespace EMClassification.ConverseGlue
open Set Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000

def actualAngularThetaColumn (θ φ:ℝ) : SpaceModel:=
  WithLp.toLp 2 ![Real.cos θ*Real.cos φ,Real.cos θ*Real.sin φ,-Real.sin θ]

def actualAngularPhiColumn (θ φ:ℝ) : SpaceModel:=
  WithLp.toLp 2 ![-Real.sin θ*Real.sin φ,Real.sin θ*Real.cos φ,0]

theorem original_actual_coordinate_sphere_two_angular_derivatives (θ φ:ℝ) :
    HasDerivAt (fun θ=>angularDirection θ φ) (actualAngularThetaColumn θ φ) θ∧
    HasDerivAt (fun φ=>angularDirection θ φ) (actualAngularPhiColumn θ φ) φ := by
  let L:Spatial≃L[ℝ]SpaceModel:=(WithLp.linearEquiv 2 ℝ Spatial).symm.toContinuousLinearEquiv
  have Hθ : HasDerivAt (fun t:ℝ=>![Real.sin t*Real.cos φ,Real.sin t*Real.sin φ,Real.cos t])
      ![Real.cos θ*Real.cos φ,Real.cos θ*Real.sin φ,-Real.sin θ] θ:=by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (Real.hasDerivAt_sin θ).mul_const (Real.cos φ)
    · exact (Real.hasDerivAt_sin θ).mul_const (Real.sin φ)
    · exact Real.hasDerivAt_cos θ
  have Hφ : HasDerivAt (fun t:ℝ=>![Real.sin θ*Real.cos t,Real.sin θ*Real.sin t,Real.cos θ])
      ![-Real.sin θ*Real.sin φ,Real.sin θ*Real.cos φ,0] φ:=by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · change HasDerivAt (fun t=>Real.sin θ*Real.cos t) (-Real.sin θ*Real.sin φ) φ
      simpa only [mul_neg,neg_mul] using (Real.hasDerivAt_cos φ).const_mul (Real.sin θ)
    · exact (Real.hasDerivAt_sin φ).const_mul (Real.sin θ)
    · exact hasDerivAt_const φ (Real.cos θ)
  exact ⟨L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ Hθ,
    L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt φ Hφ⟩

theorem original_actual_angular_direction_is_unit (θ φ:ℝ) :
    ‖angularDirection θ φ‖=1 := by
  have H := EuclideanSpace.real_norm_sq_eq (angularDirection θ φ)
  rw [Fin.sum_univ_three] at H
  change ‖angularDirection θ φ‖^2=
    (Real.sin θ*Real.cos φ)^2+(Real.sin θ*Real.sin φ)^2+(Real.cos θ)^2 at H
  have A : ‖angularDirection θ φ‖^2=1 := by
    calc
      _=(Real.sin θ)^2*((Real.sin φ)^2+(Real.cos φ)^2)+(Real.cos θ)^2 := by rw [H]; ring
      _=1:=by rw [Real.sin_sq_add_cos_sq,mul_one,Real.sin_sq_add_cos_sq]
  nlinarith only [A,norm_nonneg (angularDirection θ φ)]

theorem original_actual_angular_cross_is_signed_outward_sphere_area
    (θ φ:ℝ) :
    let a:=actualAngularThetaColumn θ φ
    let b:=actualAngularPhiColumn θ φ
    let n:=angularDirection θ φ
    a 1*b 2-a 2*b 1=Real.sin θ*n 0∧
    a 2*b 0-a 0*b 2=Real.sin θ*n 1∧
    a 0*b 1-a 1*b 0=Real.sin θ*n 2 := by
  intro a b n
  constructor
  · change (Real.cos θ*Real.sin φ)*0-(-Real.sin θ)*(Real.sin θ*Real.cos φ)=
      Real.sin θ*(Real.sin θ*Real.cos φ)
    ring
  constructor
  · change (-Real.sin θ)*(-Real.sin θ*Real.sin φ)-(Real.cos θ*Real.cos φ)*0=
      Real.sin θ*(Real.sin θ*Real.sin φ)
    ring
  · change (Real.cos θ*Real.cos φ)*(Real.sin θ*Real.cos φ)-
      (Real.cos θ*Real.sin φ)*(-Real.sin θ*Real.sin φ)=Real.sin θ*Real.cos θ
    calc
      _=Real.sin θ*Real.cos θ*(Real.sin φ^2+Real.cos φ^2):=by ring
      _=_:=by rw [Real.sin_sq_add_cos_sq,mul_one]

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_coordinate_sphere_two_angular_derivatives
#print axioms EMClassification.ConverseGlue.original_actual_angular_direction_is_unit
#print axioms EMClassification.ConverseGlue.original_actual_angular_cross_is_signed_outward_sphere_area
