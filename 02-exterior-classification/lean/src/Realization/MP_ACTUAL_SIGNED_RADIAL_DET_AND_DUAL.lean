import TOD2_REALIZATION_MP_ACTUAL_ANALYTIC_METRIC

/-! The determinant of the true signed MP radial/time block
is exactly −1 on both sides, including r=0. Consequently the
radial inverse is the regular adjugate, without a punctured
limit assumption. -/
namespace EMClassification
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
namespace MPCenters
variable {k:ℕ}

theorem mpSignedCollar_original_time_radial_determinant
    (P:MPCenters k) (i:Fin k) (ε:ℝ) (e:ε^2=1) (x:ℝ×Spatial)
    (non:P.mpSignedCollarDenominator i x≠0) :
    P.mpSignedCollarMetricTime i x*P.mpSignedCollarMetricRadial i x-
      (P.mpSignedCollarMetricCross i ε x)^2= -1 := by
  let A := P.mpSignedCollarDenominator i x
  let B := P.mpSignedCollarLeading i x
  let h := P.actualMPRegularSignedFactor i x.1 x.2
  have diff : A-B=x.1^2*h := by
    unfold A B h mpSignedCollarDenominator mpSignedCollarLeading mpCollarRegular mpCollarLeading
    ring
  change -(x.1/A)^2*(h*(A+B)*(A^2+B^2)/A^2)-(ε*(B/A)^2)^2= -1
  rw [mul_pow,e,one_mul]
  field_simp [show A≠0 from non]
  have key : x.1^2*h= A-B := diff.symm
  calc
    _ = -(x.1^2*h)*(A+B)*(A^2+B^2)-B^4 := by ring
    _ = _ := by rw [key];ring

def mpSignedActualRadialTime (P:MPCenters k) (i:Fin k) (ε:ℝ) (x:ℝ×Spatial)
    (u v:ℝ×ℝ) : ℝ :=
  P.mpSignedCollarMetricTime i x*u.1*v.1+
    P.mpSignedCollarMetricCross i ε x*(u.1*v.2+u.2*v.1)+
    P.mpSignedCollarMetricRadial i x*u.2*v.2

theorem mpSignedCollar_original_time_radial_dual
    (P:MPCenters k) (i:Fin k) (ε:ℝ) (e:ε^2=1) (x:ℝ×Spatial)
    (non:P.mpSignedCollarDenominator i x≠0) (α β:ℝ) (u:ℝ×ℝ) :
    let R := P.mpSignedCollarMetricRadial i x
    let C := P.mpSignedCollarMetricCross i ε x
    let T := P.mpSignedCollarMetricTime i x
    P.mpSignedActualRadialTime i ε x (-R*α+C*β,C*α-T*β) u=α*u.1+β*u.2 := by
  intro R C T
  have d : T*R-C^2= -1 := P.mpSignedCollar_original_time_radial_determinant i ε e x non
  unfold mpSignedActualRadialTime
  change T*(-R*α+C*β)*u.1+C*((-R*α+C*β)*u.2+(C*α-T*β)*u.1)+R*(C*α-T*β)*u.2=_
  calc
    _= -(T*R-C^2)*(α*u.1+β*u.2) := by ring
    _=_ := by rw [d];ring

theorem mpSignedCollar_original_time_radial_inverse_coefficients_analytic
    (P:MPCenters k) (i:Fin k) (ε:ℝ) (n:Spatial) :
    AnalyticAt ℝ (fun x=> -P.mpSignedCollarMetricRadial i x) (0,n) ∧
    AnalyticAt ℝ (P.mpSignedCollarMetricCross i ε) (0,n) ∧
    AnalyticAt ℝ (fun x=> -P.mpSignedCollarMetricTime i x) (0,n) := by
  have a := P.mpSignedActual_four_metric_and_potential_analytic i ε n (P.mass_pos i).ne'
  exact ⟨a.2.2.1.neg,a.2.1,a.1.neg⟩

end MPCenters
end
end EMClassification
#print axioms EMClassification.MPCenters.mpSignedCollar_original_time_radial_determinant
#print axioms EMClassification.MPCenters.mpSignedCollar_original_time_radial_dual
#print axioms EMClassification.MPCenters.mpSignedCollar_original_time_radial_inverse_coefficients_analytic
