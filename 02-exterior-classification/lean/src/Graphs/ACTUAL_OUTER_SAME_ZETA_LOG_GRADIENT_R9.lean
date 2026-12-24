import TOD4_GRAPH_ACTUAL_OUTER_FLAT_HEIGHT_SOURCE_SAME_GRAPH_R3
import TOD4_GRAPH_ACTUAL_OUTER_S0_SAME_REGISTERED_RANK_ONE_METRIC_R6
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TOD6_HORIZON_LOG_CHAIN_RULE_R4

open Set Filter Function
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The actual ζ=σ/sqrt(1−q) occurring in the original graph
equation pays the logarithmic source on its genuine Cartesian
axes, with neither q fixed nor an artificial comparison slope. -/
theorem actualGraph_outer_same_zeta_log_gradient_read
    (σ q : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3)
    (s : 0<σ x) (P : 0<1-q x)
    (S : DifferentiableAt ℝ σ x) (Q : DifferentiableAt ℝ q x) :
    let ζ := fun y=>σ y/Real.sqrt (1-q y)
    normCutSpatialPartial ζ x i/ζ x=
      normCutSpatialPartial σ x i/σ x+normCutSpatialPartial q x i/(2*(1-q x)) := by
  intro ζ
  let D : (SpaceModel→ℝ)→ℝ := fun f=>normCutSpatialPartial f x i
  let r : SpaceModel→ℝ := fun y=>Real.sqrt (1-q y)
  have R0 : 0<r x := Real.sqrt_pos.mpr P
  have S2 : (r x)^2=1-q x := Real.sq_sqrt P.le
  have hEq : (fun y : SpaceModel=>1-q y)=ᶠ[𝓝 x](fun y=> -q y+1) :=
    Eventually.of_forall (fun y=>by ring)
  have hq := (Q.hasFDerivAt.neg.add_const (1:ℝ)).congr_of_eventuallyEq hEq
  have hr : HasFDerivAt r ((1/(2*r x)) • (-(fderiv ℝ q x))) x :=
    (Real.hasDerivAt_sqrt P.ne').comp_hasFDerivAt x hq
  have rD : DifferentiableAt ℝ r x := hr.differentiableAt
  have E : D r= -(D q)/(2*r x) := by
    change (fderiv ℝ r x) (endUnitAxis i)=_
    rw [hr.fderiv]
    simp only [D,normCutSpatialPartial,_root_.smul_apply,_root_.neg_apply,smul_eq_mul]
    ring
  have H : D ζ=D σ/r x-σ x*D r/(r x)^2 := by
    simpa only [D,ζ,normCutSpatialPartial,add_zero] using
      horizon_log_test_quotient_derivative (v:=r) (ψ:=σ) rD S (τ:=0)
        (by simpa only [add_zero] using R0.ne') (endUnitAxis i)
  change D ζ/ζ x=D σ/σ x+D q/(2*(1-q x))
  rw [H,E,←S2]
  change (D σ/r x-σ x*(-D q/(2*r x))/(r x)^2)/(σ x/r x)=_
  field_simp [R0.ne',s.ne']
  ring
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_outer_same_zeta_log_gradient_read