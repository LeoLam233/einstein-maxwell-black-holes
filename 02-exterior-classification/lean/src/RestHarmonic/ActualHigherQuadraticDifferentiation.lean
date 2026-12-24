import integration_tod3.RestActualHigherNativeCalculus

/-! Differentiating the native nondivergence equation keeps
its actual principal term. The other term is explicitly
a coefficient derivative times an old Hessian. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_differentiate_spatial_principal_with_same_Hessian
    (a : SpaceModel→Matrix Ix3 Ix3 ℝ) (u : SpaceModel→ℝ)
    (U : Set SpaceModel) (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (x : SpaceModel) (hx : x∈U)
    (ha : ∀ i j,DifferentiableAt ℝ (fun y=>a y i j) x) (d : Ix3) :
    graphDir (endUnitAxis d) (fun y=>∑ i : Ix3,∑ j : Ix3,a y i j*graphCoreHessian u y i j) x=
      (∑ i : Ix3,∑ j : Ix3,graphDir (endUnitAxis d) (fun y=>a y i j) x*graphCoreHessian u x i j)+
      ∑ i : Ix3,∑ j : Ix3,a x i j*graphCoreHessian (graphDir (endUnitAxis d) u) x i j := by
  let e := endUnitAxis d
  let L (i j : Ix3) (y : SpaceModel) := a y i j*graphCoreHessian u y i j
  have LH (i j : Ix3) : DifferentiableAt ℝ (fun y=>graphCoreHessian u y i j) x :=
    (((rest_actual_axis_ContDiffOn_all U hU (graphDir (endUnitAxis j) u)
      (rest_actual_axis_ContDiffOn_all U hU u hu j) i) x hx).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
  have hL (i j : Ix3) : DifferentiableAt ℝ (L i j) x := (ha i j).mul (LH i j)
  have hSum (i : Ix3) : DifferentiableAt ℝ (fun y=>∑ j : Ix3,L i j y) x :=
    DifferentiableAt.fun_sum (fun j _=>hL i j)
  have H (i j : Ix3) : graphDir e (L i j) x=
      graphDir e (fun y=>a y i j) x*graphCoreHessian u x i j+
        a x i j*graphCoreHessian (graphDir e u) x i j := by
    have P := rest_actual_coordinate_direction_product (fun y=>a y i j)
      (fun y=>graphCoreHessian u y i j) x e (ha i j) (LH i j)
    rw [rest_actual_graphHessian_differentiates_in_native_order U hU u hu x hx i j d] at P
    exact P
  change graphDir e (fun y=>∑ i : Ix3,∑ j : Ix3,L i j y) x=_
  rw [rest_actual_coordinate_direction_sum _ x hSum e]
  simp_rw [rest_actual_coordinate_direction_sum (L _) x (hL _) e,H,Finset.sum_add_distrib]
  rfl

theorem rest_actual_differentiate_true_quadratic_source
    {I : Type*} [Fintype I] (c : I→I→SpaceModel→ℝ) (v : I→SpaceModel→ℝ)
    (x e : SpaceModel) (hc : ∀ a b,DifferentiableAt ℝ (c a b) x)
    (hv : ∀ a,DifferentiableAt ℝ (v a) x) :
    graphDir e (fun y=>∑ a,∑ b,c a b y*v a y*v b y) x=
      (∑ a,∑ b,graphDir e (c a b) x*v a x*v b x)+
      (∑ a,∑ b,c a b x*graphDir e (v a) x*v b x)+
      ∑ a,∑ b,c a b x*v a x*graphDir e (v b) x := by
  let L (a b : I) (y : SpaceModel) := c a b y*v a y*v b y
  have hL (a b : I) : DifferentiableAt ℝ (L a b) x := ((hc a b).mul (hv a)).mul (hv b)
  have hSum (a : I) : DifferentiableAt ℝ (fun y=>∑ b : I,L a b y) x :=
    DifferentiableAt.fun_sum (fun b _=>hL a b)
  have H (a b : I) : graphDir e (L a b) x=graphDir e (c a b) x*v a x*v b x+
      c a b x*graphDir e (v a) x*v b x+c a b x*v a x*graphDir e (v b) x := by
    unfold L
    have D := (hc a b).mul (hv a)
    change DifferentiableAt ℝ (fun y=>c a b y*v a y) x at D
    rw [rest_actual_coordinate_direction_product (fun y=>c a b y*v a y) (v b) x e D (hv b),
      rest_actual_coordinate_direction_product _ _ x e (hc a b) (hv a)]
    ring
  change graphDir e (fun y=>∑ a : I,∑ b : I,L a b y) x=_
  rw [rest_actual_coordinate_direction_sum _ x hSum e]
  simp_rw [rest_actual_coordinate_direction_sum (L _) x (hL _) e,H,Finset.sum_add_distrib]

#print axioms rest_actual_differentiate_spatial_principal_with_same_Hessian
#print axioms rest_actual_differentiate_true_quadratic_source
end
end EMClassification.Tod3.RestHarmonic