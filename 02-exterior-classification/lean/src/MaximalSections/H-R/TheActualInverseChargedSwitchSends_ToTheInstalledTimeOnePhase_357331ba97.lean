import C30RSeatEndsTheParameterizedInstalledExtremeCapIsExactlyItsActualNormalizedCorotatingFourMetricInTheTrueInverseSwitchCoordinatesOnBothPagesAtEveryPhysicalTimeR2
import C30RTod5TheActualActiveExtremeComparisonDirectionKeepsItsOwnTimelikeOriginalPathInTheGenuineChangedCoframe

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap Matrix C30RSeatEnds
open Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "TV" => (ℝ×ℝ×Ω)

variable {C : Type*} [TopologicalSpace C] [ChartedSpace Ω C] [IsManifold PC ∞ C]

/-- The time derivative of the same inverse switch, in the scaled
negative-drift direction of its native extreme cylinder, transports
both real angular velocities of the installed cap. -/
theorem c30rTod5_the_actual_scaled_extreme_drift_line_maps_to_its_literal_time_one_stationary_minus_both_angular_columns
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(σ side g ε:ℝ)(sg:σ^2=1)(sideNe:side≠0)(gp:0<g)(ep:0<ε)
    (P:StationaryFlow C)(flow:ContMDiff (RModel.prod PC) PC ∞ (fun v:ℝ×C=>P.eval v.1 v.2))
    (θ:OpenPartialHomeomorph C Ω)(forward:ContMDiffOn PC PC ∞ θ θ.source)
    (back:ContMDiffOn PC PC ∞ θ.symm θ.target)(i:C)(z:E):
    let c:=chartAt Ω i
    let a:=c30rTod5CanonicalTravelSlots z
    let β:=a.2.2
    let x:=c.symm β
    let q:=-a.1/ε
    let y:=P.eval q x
    let h:=actualChargedExtremeSignedSwitchInverse L σ side g ε P θ i
    let J:=fderiv ℝ (fun v:Ω=>θ (P.eval q (c.symm v))) β
    let Y:=deriv (fun t:ℝ=>θ (P.eval t y)) 0
    β∈c.target→y∈θ.source→
    ∀ (w w':Ω),J w=w' →
    let v:=c30rTod5CanonicalTravelSlots.symm (1,0,(-a.2.1) • w)
    let u:=actualAxisRepack.symm ((1:ℝ),L (0,-(σ • Y+(ε*a.2.1) • (σ • w'))))
    DifferentiableAt ℝ h z ∧
      fderiv ℝ h z v=(σ/ε) • u := by
  intro c a β x q y h J Y cb yt w w' hw v u
  have C := the_inverse_clock_of_the_genuine_charged_extreme_switch_uses_the_actual_spatial_derivative_of_its_old_angle_and_the_literal_opposite_stationary_speed_on_the_time_column
    L σ side g ε sg P flow θ forward i z cb yt ((1:ℝ),0,(-a.2.1) • w)
  have y' : P.eval (-(σ*(σ*a.1/ε))) x=y:=by
    change P.eval _ x=P.eval (-a.1/ε) x
    rw [show -(σ*(σ*a.1/ε))= -a.1/ε by field_simp;linear_combination -a.1*sg]
  have hs:=the_true_inverse_material_chart_of_the_extreme_signed_switch_has_a_smooth_physical_inverse_and_exactly_the_required_nonsingular_temporal_coframe
    L σ side g ε sg sideNe gp.ne' ep.ne' P flow θ forward back i z
  refine ⟨(hs cb (y'.symm ▸ yt)).1.differentiableAt (by simp),?_⟩
  have col : c30rTod5TrueSignedTubeColumns L (fderiv ℝ h z v)=
      (σ/ε*1,side*g*ε*0,J ((-a.2.1) • w)+(-(1:ℝ)/ε) • Y) := C
  let Q := c30rTod5AbsoluteStationarySignedTravelSlots L
  apply Q.injective
  change c30rTod5TrueSignedTubeColumns L (fderiv ℝ h z v)=Q ((σ/ε) • u)
  rw [col,Q.map_smul]
  have B : Q u=(1,0,-(σ • Y+(ε*a.2.1) • (σ • w'))) := by
    change ((actualAxisRepack u).1,L.symm (actualAxisRepack u).2)=_
    unfold u
    rw [ContinuousLinearEquiv.apply_symm_apply,L.symm_apply_apply]
  rw [B]
  apply Prod.ext
  · change σ/ε*1=σ/ε*1
    rfl
  apply Prod.ext
  · change side*g*ε*0=(σ/ε)*0
    simp
  change J ((-a.2.1) • w)+(-(1:ℝ)/ε) • Y=
    (σ/ε) • (-(σ • Y+(ε*a.2.1) • (σ • w')))
  have s₁ : (σ/ε)*σ=1/ε := by field_simp [ep.ne']; nlinarith only [sg]
  have s₂ : (σ/ε)*(ε*a.2.1)*σ=a.2.1 := by field_simp [ep.ne']; linear_combination a.2.1*sg
  rw [map_smul,hw,smul_neg,smul_add,smul_smul,smul_smul,smul_smul,s₁,s₂,neg_div,neg_smul,neg_smul]
  abel

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_scaled_extreme_drift_line_maps_to_its_literal_time_one_stationary_minus_both_angular_columns
