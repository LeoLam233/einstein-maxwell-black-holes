import integration_tod3.RestNewtonActualSameFieldRates
import integration_tod3.RestNewtonActualQuantitativeRates

/-! The supercritical step between the last fractional decay and
the exact O(r⁻¹) state includes the directional derivatives of
the same native field and its own Newton mass. -/
namespace EMClassification.Tod3.RestNewton
open Set Filter Metric MeasureTheory Tod4
open scoped Topology ContDiff ENNReal
noncomputable section
set_option autoImplicit false

theorem actual_rest_supercritical_gradient_Newton_monopole
    (f : SpaceModel→ℝ) (t C : ℝ) (t3 : 3<t) (t4 : t<4) (C0 : 0≤C)
    (fm : Measurable f) (fs : ∀ y,|f y|≤C*actualRestSourceWeight t y)
    (x : SpaceModel) (r2 : 2≤‖x‖) (i : Ix3) :
    let J := (volume : Measure SpaceModel).real (closedBall 0 1)+4*Real.pi*(‖x‖/2)^(4-t)/(4-t)
    Integrable (fun y=>graphNewtonGradient (x-y) i*f y) volume ∧
    |(∫ y,graphNewtonGradient (x-y) i*f y)-graphNewtonGradient x i*(∫ y,f y)|≤
      actualRestWeightedCenteredPrice 2 t graphNewtonScale (32*graphNewtonScale) C ‖x‖ J := by
  let k := fun z=>graphNewtonGradient z i
  have x0 : 0<‖x‖ := by linarith only [r2]
  have sx : 1≤‖x‖/2 := by linarith only [r2]
  have a : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have hJ := actual_rest_supercritical_first_moment t (‖x‖/2) t3 t4 sx
  obtain ⟨I,P⟩ := actual_rest_weighted_centered_same_source
    k f 2 t graphNewtonScale (32*graphNewtonScale) C _
      (by norm_num) (by norm_num) t3 a (by positivity) C0
      (actual_rest_weighted_Newton_gradient_measurable i) fm
      (fun y=>actual_rest_Newton_gradient_size y i) fs x x0
      (fun y=>actual_rest_weighted_gradient_inner_difference x y i x0) hJ
  exact actual_rest_weighted_kernel_plus_same_mass k f x I
    (actual_rest_weighted_source_integrable f t C t3 C0 fm fs) _ P

theorem actual_rest_same_field_supercritical_first_jet
    (W : SpaceModel→ℝ) (b C t A : ℝ) (init : actualRestInitialJets W b C)
    (t3 : 3<t) (t4 : t<4) (A0 : 0≤A)
    (Hs : ∀y,|graphCoreLaplacian W y|≤A*actualRestSourceWeight t y)
    (x : SpaceModel) (r2 : 2≤‖x‖) :
    let μ := actualRestCriticalCoefficient W
    let J := (volume : Measure SpaceModel).real (closedBall 0 1)+4*Real.pi*(‖x‖/2)^(4-t)/(4-t)
    |W x-μ*‖x‖⁻¹|≤actualRestWeightedCenteredPrice 1 t graphNewtonScale (2*graphNewtonScale) A ‖x‖ J ∧
    ∀ i : Ix3,|graphDir (endUnitAxis i) W x+μ*‖x‖^(-3:ℝ)*x i|≤
      actualRestWeightedCenteredPrice 2 t graphNewtonScale (32*graphNewtonScale) A ‖x‖ J := by
  refine ⟨actual_rest_same_field_supercritical_mass W b C t A init t3 t4 A0 Hs x r2,?_⟩
  intro i
  let f := graphCoreLaplacian W
  rcases init with ⟨b0,C0,hw,w0,d0⟩
  have fm : Measurable f := by
    unfold f graphCoreLaplacian
    simp only [Fin.sum_univ_three]
    exact (((graphCoreHessian_smooth W hw 0 0).continuous.measurable.add
      (graphCoreHessian_smooth W hw 1 1).continuous.measurable).add
      (graphCoreHessian_smooth W hw 2 2).continuous.measurable)
  obtain ⟨Ig,Pg⟩ := actual_rest_supercritical_gradient_Newton_monopole f t A t3 t4 A0 fm Hs x r2 i
  have G := actual_rest_gradient_from_same_Laplacian W x i b C b0 C0 hw w0 d0 Ig
  change (∫ y,graphNewtonGradient (x-y) i*f y)=graphDir (endUnitAxis i) W x at G
  rw [G,actual_rest_Newton_gradient_exact_norm_slots] at Pg
  have eq : (graphNewtonScale*‖x‖^(-3:ℝ)*x i)*(∫ y,f y)=
      -(actualRestCriticalCoefficient W*‖x‖^(-3:ℝ)*x i) := by
    unfold actualRestCriticalCoefficient f
    ring
  rw [eq,sub_neg_eq_add] at Pg
  exact Pg

#print axioms actual_rest_supercritical_gradient_Newton_monopole
#print axioms actual_rest_same_field_supercritical_first_jet
end
end EMClassification.Tod3.RestNewton