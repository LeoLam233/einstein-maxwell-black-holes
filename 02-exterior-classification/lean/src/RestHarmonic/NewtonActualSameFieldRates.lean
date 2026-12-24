import integration_tod3.RestNewtonActualCutRepresentation
import integration_tod3.RestNewtonActualRestOrderMonopoles

/-! True field rather than a modeled convolution: the original
written state and all first-derivative slots are estimated by the
actual Laplacian source of that very same state. -/
namespace EMClassification.Tod3.RestNewton
open Set Filter Metric MeasureTheory Tod4
open scoped Topology ContDiff ENNReal
noncomputable section
set_option autoImplicit false

def actualRestCriticalCoefficient (W : SpaceModel→ℝ) : ℝ :=
  -graphNewtonScale*(∫ y,graphCoreLaplacian W y)

def actualRestInitialJets (W : SpaceModel→ℝ) (b C : ℝ) : Prop :=
  0<b ∧ 0≤C ∧ ContDiff ℝ ∞ W ∧
    (∀y,1≤‖y‖→ |W y|≤C*‖y‖^(-b)) ∧
    (∀y,1≤‖y‖→∀i : Ix3,|graphDir (endUnitAxis i) W y|≤C*‖y‖^(-b-1))

theorem actual_rest_same_field_subcritical_gain
    (W : SpaceModel→ℝ) (b C p A : ℝ) (init : actualRestInitialJets W b C)
    (p0 : 0<p) (p1 : p<1) (A0 : 0≤A)
    (Hs : ∀y,|graphCoreLaplacian W y|≤A*actualRestShortSourceDecay p y)
    (x : SpaceModel) (r2 : 2≤‖x‖) :
    |W x|≤graphNewtonScale*actualRestNewtonSubcriticalPrice p A (‖x‖/2) := by
  let f := graphCoreLaplacian W
  rcases init with ⟨b0,C0,hw,w0,d0⟩
  have fm : Measurable f := by
    unfold f graphCoreLaplacian
    simp only [Fin.sum_univ_three]
    exact (((graphCoreHessian_smooth W hw 0 0).continuous.measurable.add
      (graphCoreHessian_smooth W hw 1 1).continuous.measurable).add
      (graphCoreHessian_smooth W hw 2 2).continuous.measurable)
  obtain ⟨I,price⟩ := actual_rest_subcritical_Newton_same_far_source f p A p0 p1 A0 fm Hs x r2
  have R := actual_rest_potential_from_same_Laplacian W x b C b0 C0 hw w0 d0 I
  have H : |∫ y,graphNewtonPotential (x-y)*f y|≤∫ y,|graphNewtonPotential (x-y)*f y| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=volume)
      (fun y=>graphNewtonPotential (x-y)*f y)
  change (∫ y,graphNewtonPotential (x-y)*f y)=W x at R
  rw [R] at H
  exact H.trans price

theorem actual_rest_same_field_supercritical_mass
    (W : SpaceModel→ℝ) (b C t A : ℝ) (init : actualRestInitialJets W b C)
    (t3 : 3<t) (t4 : t<4) (A0 : 0≤A)
    (Hs : ∀y,|graphCoreLaplacian W y|≤A*actualRestSourceWeight t y)
    (x : SpaceModel) (r2 : 2≤‖x‖) :
    let J := (volume : Measure SpaceModel).real (closedBall 0 1)+4*Real.pi*(‖x‖/2)^(4-t)/(4-t)
    |W x-actualRestCriticalCoefficient W*‖x‖⁻¹|≤
      actualRestWeightedCenteredPrice 1 t graphNewtonScale (2*graphNewtonScale) A ‖x‖ J := by
  let f := graphCoreLaplacian W
  rcases init with ⟨b0,C0,hw,w0,d0⟩
  have fm : Measurable f := by
    unfold f graphCoreLaplacian
    simp only [Fin.sum_univ_three]
    exact (((graphCoreHessian_smooth W hw 0 0).continuous.measurable.add
      (graphCoreHessian_smooth W hw 1 1).continuous.measurable).add
      (graphCoreHessian_smooth W hw 2 2).continuous.measurable)
  obtain ⟨I,price⟩ := actual_rest_supercritical_same_Newton_monopole f t A t3 t4 A0 fm Hs x r2
  have R := actual_rest_potential_from_same_Laplacian W x b C b0 C0 hw w0 d0 I
  change (∫ y,graphNewtonPotential (x-y)*f y)=W x at R
  rw [R,actualNewton_potential_length] at price
  have eq : (-graphNewtonScale*‖x‖⁻¹)*(∫ y,f y)=actualRestCriticalCoefficient W*‖x‖⁻¹ := by
    unfold actualRestCriticalCoefficient f
    ring
  rw [eq] at price
  exact price

theorem actual_rest_same_field_critical_mass_and_gradient
    (W : SpaceModel→ℝ) (b C A : ℝ) (init : actualRestInitialJets W b C)
    (Hs : actualRestCriticalSourceBound (graphCoreLaplacian W) A)
    (x : SpaceModel) (r2 : 2≤‖x‖) :
    let μ := actualRestCriticalCoefficient W
    let J := (volume : Measure SpaceModel).real (closedBall 0 1)+4*Real.pi*Real.log (‖x‖/2)
    |W x-μ*‖x‖⁻¹|≤graphNewtonScale*actualRestCriticalRemainderPrice A ‖x‖ ∧
      ∀ i : Ix3,|graphDir (endUnitAxis i) W x+μ*‖x‖^(-3:ℝ)*x i|≤
        actualRestWeightedCenteredPrice 2 4 graphNewtonScale (32*graphNewtonScale) A ‖x‖ J := by
  let f := graphCoreLaplacian W
  rcases init with ⟨b0,C0,hw,w0,d0⟩
  obtain ⟨I,price⟩ := actual_rest_critical_Newton_monopole f A Hs x r2
  have R := actual_rest_potential_from_same_Laplacian W x b C b0 C0 hw w0 d0 I
  change (∫ y,graphNewtonPotential (x-y)*f y)=W x at R
  refine ⟨?_,?_⟩
  · rw [R,actualNewton_potential_length] at price
    have eq : (-graphNewtonScale*‖x‖⁻¹)*(∫ y,f y)=actualRestCriticalCoefficient W*‖x‖⁻¹ := by
      unfold actualRestCriticalCoefficient f
      ring
    rwa [eq] at price
  · intro i
    obtain ⟨Ig,Pg⟩ := actual_rest_critical_gradient_Newton_monopole f A Hs x r2 i
    have G := actual_rest_gradient_from_same_Laplacian W x i b C b0 C0 hw w0 d0 Ig
    change (∫ y,graphNewtonGradient (x-y) i*f y)=graphDir (endUnitAxis i) W x at G
    rw [G,actual_rest_Newton_gradient_exact_norm_slots] at Pg
    have eq : (graphNewtonScale*‖x‖^(-3:ℝ)*x i)*(∫ y,f y)=
        -(actualRestCriticalCoefficient W*‖x‖^(-3:ℝ)*x i) := by
      unfold actualRestCriticalCoefficient f
      ring
    rw [eq,sub_neg_eq_add] at Pg
    exact Pg

#print axioms actual_rest_same_field_subcritical_gain
#print axioms actual_rest_same_field_supercritical_mass
#print axioms actual_rest_same_field_critical_mass_and_gradient
end
end EMClassification.Tod3.RestNewton
