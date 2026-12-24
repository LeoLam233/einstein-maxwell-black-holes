import TOD4_SCHAUDER_NEWTON_ACTUAL_THIRD_R5
import TOD4_SCHAUDER_ACTUAL_HESSIAN_L2_ENERGY_R2
import Mathlib.Analysis.Calculus.MeanValue

/-! Regularized Newton potentials are genuine smooth functions
and uniformly dominated off the pole by the original potential
and its corresponding derivative. This enables the weak ∂N
identity by dominated convergence without a sphere-boundary API. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
noncomputable section

def graphNewtonRegular (t : ℝ) (x : SpaceModel) : ℝ :=
  -graphNewtonScale*(graphNewtonQ x+t)^(-(1/2):ℝ)

def graphNewtonRegularGradient (t : ℝ) (x : SpaceModel) (i : Ix3) : ℝ :=
  graphNewtonScale*(graphNewtonQ x+t)^(-(3/2):ℝ)*x i

theorem actualNewtonQ_nonnegative (x : SpaceModel) : 0≤graphNewtonQ x := by
  rw [graphNewtonQ_norm]
  positivity

theorem actualNewton_regular_differentiates (t : ℝ) (ht : 0<t) (x u : SpaceModel) :
    DifferentiableAt ℝ (graphNewtonRegular t) x ∧
    fderiv ℝ (graphNewtonRegular t) x u=
    graphNewtonScale*(graphNewtonQ x+t)^(-(3/2):ℝ)*(∑ i : Ix3,x i*u i) := by
  have hq : 0<graphNewtonQ x+t := add_pos_of_nonneg_of_pos (actualNewtonQ_nonnegative x) ht
  have hd : DifferentiableAt ℝ graphNewtonQ x := by
    unfold graphNewtonQ
    apply DifferentiableAt.fun_sum
    intro i _
    exact (PiLp.proj 2 (fun _ : Ix3=>ℝ) i).differentiableAt.pow 2
  have d := (((Real.hasDerivAt_rpow_const (p:=(-(1/2):ℝ)) (x:=graphNewtonQ x+t)
    (Or.inl hq.ne')).comp_hasFDerivAt x (hd.hasFDerivAt.add_const t)).const_mul (-graphNewtonScale))
  exact ⟨d.differentiableAt,by
    have H := congrArg (fun A : SpaceModel→L[ℝ]ℝ=>A u) d.fderiv
    change fderiv ℝ (graphNewtonRegular t) x u=_ at H
    rw [H]
    simp only [smul_apply,smul_eq_mul,actualGraphNewtonQ_first]
    rw [show (-(1/2):ℝ)-1= -(3/2) by norm_num]
    ring⟩

theorem actualNewton_regular_axis_differentiates (t : ℝ) (ht : 0<t) (x : SpaceModel) (i : Ix3) :
    fderiv ℝ (graphNewtonRegular t) x (endUnitAxis i)=graphNewtonRegularGradient t x i := by
  rw [(actualNewton_regular_differentiates t ht x (endUnitAxis i)).2]
  have he (k : Ix3) : endUnitAxis i k=(if i=k then 1 else 0) := rfl
  simp only [he,mul_ite,mul_one,mul_zero]
  simp [graphNewtonRegularGradient]

theorem actualNewton_regular_dominated (t : ℝ) (ht : 0<t) (x : SpaceModel) (hx : x≠0) (i : Ix3) :
    |graphNewtonRegular t x|≤|graphNewtonPotential x| ∧
      |graphNewtonRegularGradient t x i|≤|graphNewtonGradient x i| := by
  have hQ : 0<graphNewtonQ x := by rw [graphNewtonQ_norm]; positivity
  have P (p : ℝ) (hp : p≤0) : (graphNewtonQ x+t)^p≤graphNewtonQ x^p :=
    Real.rpow_le_rpow_of_nonpos hQ (le_add_of_nonneg_right ht.le) hp
  have hQn : 0≤graphNewtonQ x+t := (add_pos hQ ht).le
  unfold graphNewtonRegular graphNewtonPotential graphNewtonRegularGradient graphNewtonGradient
  simp only [abs_mul,abs_of_nonneg (Real.rpow_nonneg hQ.le _),abs_of_nonneg (Real.rpow_nonneg hQn _)]
  exact ⟨mul_le_mul_of_nonneg_left (P _ (by norm_num)) (abs_nonneg _),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (P _ (by norm_num)) (abs_nonneg _)) (abs_nonneg _)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_regular_differentiates
#print axioms EMClassification.Tod4.actualNewton_regular_axis_differentiates
#print axioms EMClassification.Tod4.actualNewton_regular_dominated
