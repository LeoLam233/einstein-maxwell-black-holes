import integration_tod3.SpinActualMollificationL1
import TOD4_SCHAUDER_NEWTON_ACTUAL_CONVOLUTION_TAIL_R3

/-! Same unit-mass normalized kernel on the actual Euclidean
chart. Its weighted variance yields Jensen without presuming
boundedness or smoothness of the actual weak Hessian. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff
noncomputable section

theorem actualGraph_mollification_Jensen_square
    (φ : ContDiffBump (0:SpaceModel)) (u : SpaceModel→ℝ)
    (i : Integrable u volume) (i₂ : Integrable (fun x=>u x^2) volume) (x : SpaceModel) :
    (realMollification volume (φ.normed volume) u x)^2≤
      realMollification volume (φ.normed volume) (fun y=>u y^2) x := by
  let K := φ.normed (volume : Measure SpaceModel)
  let ρ := fun y=>K (x-y)
  let m := realMollification volume K u x
  let a := fun y=>ρ y*u y
  let b := fun y=>ρ y*(u y)^2
  have asm : ContDiff ℝ ∞ K := φ.contDiff_normed
  have ak : HasCompactSupport K := φ.hasCompactSupport_normed
  have t := reflected_kernel_test K asm ak x
  have aI : Integrable a volume := t.integrable_mul (i.locallyIntegrable.locallyIntegrableOn _)
  have bI : Integrable b volume := t.integrable_mul (i₂.locallyIntegrable.locallyIntegrableOn _)
  have kI : Integrable ρ volume := t.1.continuous.integrable_of_hasCompactSupport t.2.1
  have k₁ : (∫ y,ρ y)=1 := by
    have H := (actualNewton_reflect_preserves_volume x).integral_comp
      (graphNewtonReflectAt_isometry x).isClosedEmbedding.measurableEmbedding K
    change (∫ y,ρ y)=∫ y,K y at H
    exact H.trans φ.integral_normed
  have M : (∫ y,a y)=m := (realMollification_read K u x).symm
  have N : (∫ y,b y)=realMollification volume K (fun y=>u y^2) x :=
    (realMollification_read K (fun y=>u y^2) x).symm
  have e : (fun y=>ρ y*(u y-m)^2)=(fun y=>b y-(2*m)*a y+m^2*ρ y) := by
    funext y
    unfold a b
    ring
  have P : 0≤∫ y,ρ y*(u y-m)^2 :=
    integral_nonneg (fun y=>mul_nonneg (φ.nonneg_normed (μ:=volume) (x-y)) (sq_nonneg _))
  rw [e] at P
  have h₁ : (∫ y,b y-(2*m)*a y+m^2*ρ y) =
      (∫ y,b y-(2*m)*a y)+(∫ y,m^2*ρ y) :=
    integral_add (bI.sub (aI.const_mul _)) (kI.const_mul _)
  have h₂ : (∫ y,b y-(2*m)*a y)=(∫ y,b y)-(∫ y,(2*m)*a y) :=
    integral_sub bI (aI.const_mul _)
  rw [h₁,h₂,integral_const_mul,integral_const_mul,k₁,M,N] at P
  change m^2≤realMollification volume K (fun y=>u y^2) x
  nlinarith only [P]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_mollification_Jensen_square
