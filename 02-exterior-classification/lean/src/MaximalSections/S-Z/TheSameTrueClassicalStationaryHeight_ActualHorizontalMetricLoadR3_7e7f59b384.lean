import C30RTod5TheTrueCartesianStationaryChainHasAHolderPrincipalAndItsEntireHorizontalLoadAlreadyDecaysWithTheMetricJet
import TOD4_GRAPH_ACTUAL_OUTER_NONCIRCULAR_TRUE_DRIFT_R2
import Mathlib.Analysis.Normed.Operator.Basic

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel

theorem c30rTod5_the_same_native_cartesian_flux_derivative_has_the_actual_spatial_and_slope_columns
    {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    (B:V→X)(Φ:Ix3→X×V→ℝ)(x p:V)(i:Ix3)
    (Bd:DifferentiableAt ℝ B x)(Fd:DifferentiableAt ℝ (Φ i) (B x,p)):
    let F:=fun (w:V×V)=>Φ i (B w.1,w.2)
    DifferentiableAt ℝ F (x,p) ∧ ∀v:V×V,
      fderiv ℝ F (x,p) v=fderiv ℝ (Φ i) (B x,p) (fderiv ℝ B x v.1,v.2):=by
  intro F
  let A:=ContinuousLinearMap.fst ℝ V V
  let C:=ContinuousLinearMap.snd ℝ V V
  have pair:HasFDerivAt (fun w:V×V=>(B w.1,w.2)) (((fderiv ℝ B x).comp A).prod C) (x,p):=
    (Bd.hasFDerivAt.comp (x,p) A.hasFDerivAt).prodMk C.hasFDerivAt
  have d:HasFDerivAt F ((fderiv ℝ (Φ i) (B x,p)).comp (((fderiv ℝ B x).comp A).prod C)) (x,p):=
    Fd.hasFDerivAt.comp (x,p) pair
  exact ⟨d.differentiableAt,fun v=>by rw [d.fderiv];rfl⟩

/-- On the same original solved graph the classical divergence
is exactly the contraction of its original Hessian with the
slope derivative. The source is the entire horizontal derivative
at the measured slope. In particular no slope-dependent
differentiation of a secant matrix is used. -/
theorem c30rTod5_the_true_cartesian_graph_equation_is_its_own_nondivergence_operator_with_the_literal_horizontal_metric_load
    {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    (B:V→X)(Φ:Ix3→X×V→ℝ)(u:V→ℝ)(x:V)
    (Bd:DifferentiableAt ℝ B x)(Uc:ContDiffAt ℝ 2 u x)
    (Fd:∀i,DifferentiableAt ℝ (Φ i) (B x,actualGraphSpatialLiftSlope u x))
    (equation:(∑i:Ix3,graphDir (endUnitAxis i)
      (fun y=>Φ i (B y,actualGraphSpatialLiftSlope u y)) x)=0):
    actualNewtonMatrixContraction (c30rTod5CartesianComposedSlopeMatrix Φ B (actualGraphSpatialLiftSlope u))
      (graphCoreHessian u) x=
    c30rTod5CartesianComposedHorizontalLoad Φ B (actualGraphSpatialLiftSlope u) x:=by
  let p:=actualGraphSpatialLiftSlope u
  let F:=fun (i:Ix3) (w:V×V)=>Φ i (B w.1,w.2)
  have U:=Uc.differentiableAt (by norm_num)
  have DD: DifferentiableAt ℝ (fderiv ℝ u) x:=
    (Uc.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have th(i:Ix3):=c30rTod5_the_same_native_cartesian_flux_derivative_has_the_actual_spatial_and_slope_columns
    B Φ x (p x) i Bd (Fd i)
  have rows(i:Ix3):=
    actualGraph_outer_actual_stationary_flux_true_classical_chain F u x i (th i).1 U DD
  have eq₀ (i:Ix3):
      fderiv ℝ (F i) (x,p x) (endUnitAxis i,0)=
        fderiv ℝ (Φ i) (B x,p x) (fderiv ℝ B x (endUnitAxis i),0):=(th i).2 _
  have eq₁ (i j:Ix3):
      actualGraphOuterActualSlopePrincipal F u x i j=
        c30rTod5CartesianComposedSlopeMatrix Φ B p x i j:=by
    unfold actualGraphOuterActualSlopePrincipal c30rTod5CartesianComposedSlopeMatrix
    rw [(th i).2 (0,endUnitAxis j)]
    change fderiv ℝ (Φ i) (B x,p x) (fderiv ℝ B x (0:V),endUnitAxis j)=_
    rw [map_zero]
  let P:=c30rTod5CartesianComposedSlopeMatrix Φ B p
  let b:=fun i:Ix3=>fderiv ℝ (Φ i) (B x,p x) (fderiv ℝ B x (endUnitAxis i),0)
  have e (i:Ix3):graphDir (endUnitAxis i) (fun y=>F i (y,actualGraphSpatialLiftSlope u y)) x=
      b i+∑j:Ix3,P x i j*graphCoreHessian u x i j:=by
    calc
      _=fderiv ℝ (F i) (x,p x) (endUnitAxis i,0)+
          ∑j:Ix3,actualGraphOuterActualSlopePrincipal F u x i j*graphCoreHessian u x i j:=rows i
      _=_ := congrArg₂ (·+·) (eq₀ i) (Finset.sum_congr rfl (fun j _=>
        congrArg (fun z:ℝ=>z*graphCoreHessian u x i j) (eq₁ i j)))
  have eqSum:(∑i:Ix3,graphDir (endUnitAxis i) (fun y=>F i (y,actualGraphSpatialLiftSlope u y)) x)=
      (∑i:Ix3,b i)+actualNewtonMatrixContraction P (graphCoreHessian u) x:=by
    calc
      _=∑i:Ix3,(b i+∑j:Ix3,P x i j*graphCoreHessian u x i j):=Finset.sum_congr rfl (fun i _=>e i)
      _=_:=by rw [Finset.sum_add_distrib];rfl
  have Z:=eqSum.symm.trans equation
  change actualNewtonMatrixContraction P (graphCoreHessian u) x= -(∑i:Ix3,b i)
  linarith only [Z]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_native_cartesian_flux_derivative_has_the_actual_spatial_and_slope_columns
#print axioms EMClassification.Tod4.c30rTod5_the_true_cartesian_graph_equation_is_its_own_nondivergence_operator_with_the_literal_horizontal_metric_load
