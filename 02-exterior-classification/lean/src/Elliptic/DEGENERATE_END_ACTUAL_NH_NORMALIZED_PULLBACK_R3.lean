import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! C30R §5 degenerate ends. The original true Gaussian-null
field is first written with r=Γ x; its full mixed covectors
then cancel under the stated v=t−1/x and angular W-flow. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev actualNHSpacetimePhase (E : Type*) := ℝ×ℝ×E

def actualNHOriginalGaussianGauge (γ : E→L[ℝ]E→L[ℝ]ℝ)
    (h : E→L[ℝ]ℝ) (f r : ℝ) (u v : actualNHSpacetimePhase E) : ℝ :=
  u.1*v.2.1+v.1*u.2.1+r^2*f*u.1*v.1+
    r*u.1*h v.2.2+r*v.1*h u.2.2+γ u.2.2 v.2.2

def actualNHSameOneNormalizedModel (γ : E→L[ℝ]E→L[ℝ]ℝ)
    (Γ x : ℝ) (W : E) (u v : actualNHSpacetimePhase E) : ℝ :=
  Γ*(u.1*v.2.1+v.1*u.2.1-x^2*u.1*v.1)+
    γ (u.2.2+(x*u.1) • W) (v.2.2+(x*v.1) • W)

theorem actualNH_original_Gaussian_reread_after_true_Gamma_radius
    (γ : E→L[ℝ]E→L[ℝ]ℝ) (h A : E→L[ℝ]ℝ) (Γ x f : ℝ) (W : E)
    (s : ∀ u v,γ u v=γ v u)
    (mix : ∀ u,γ W u=Γ*h u+A u)
    (scalar : Γ^2*f= -Γ+γ W W)
    (u v : actualNHSpacetimePhase E) :
    let R := fun w : actualNHSpacetimePhase E=>(w.1,Γ*w.2.1+x*A w.2.2,w.2.2)
    actualNHOriginalGaussianGauge γ h f (Γ*x) (R u) (R v)=
      actualNHSameOneNormalizedModel γ Γ x W u v := by
  intro R
  unfold actualNHOriginalGaussianGauge actualNHSameOneNormalizedModel
  dsimp only [R]
  have Q : (Γ*x)^2*f=x^2*(-Γ+γ W W) := by
    calc
      _=x^2*(Γ^2*f) := by ring
      _=_ := by rw [scalar]
  rw [Q]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,mix _]
  rw [s u.2.2 W,mix]
  ring

def actualNHDegenerateStaticTimeModel (γ : E→L[ℝ]E→L[ℝ]ℝ)
    (Γ x : ℝ) (W : E) (u v : actualNHSpacetimePhase E) : ℝ :=
  Γ*(-x^2*u.1*v.1+u.2.1*v.2.1/x^2)+
    γ (u.2.2+(x*u.1) • W) (v.2.2+(x*v.1) • W)

theorem actualNH_cancels_both_radial_parts_in_the_same_corotating_change
    (γ θ : E→L[ℝ]E→L[ℝ]ℝ) (Γ x : ℝ) (x₀ : x≠0) (W U : E)
    (C : E→L[ℝ]E) (CW : C U=W) (iso : ∀ a b,γ (C a) (C b)=θ a b)
    (u v : actualNHSpacetimePhase E) :
    let J := fun w : actualNHSpacetimePhase E=>
      (w.1+w.2.1/x^2,w.2.1,C w.2.2-(w.2.1/x) • W)
    actualNHSameOneNormalizedModel γ Γ x W (J u) (J v)=
      actualNHDegenerateStaticTimeModel θ Γ x U u v := by
  intro J
  have E (w : actualNHSpacetimePhase E) :
      (J w).2.2+(x*(J w).1) • W=C (w.2.2+(x*w.1) • U) := by
    change C w.2.2-(w.2.1/x) • W+(x*(w.1+w.2.1/x^2)) • W=C (w.2.2+(x*w.1) • U)
    rw [map_add,map_smul,CW,sub_eq_add_neg,add_assoc,←neg_smul,←add_smul]
    congr 2
    field_simp [x₀]
    ring
  unfold actualNHSameOneNormalizedModel actualNHDegenerateStaticTimeModel
  rw [E,E,iso]
  dsimp only [J]
  field_simp [x₀]
  ring

theorem actualNH_true_radius_time_map_scalar_derivatives
    (x : ℝ) (x₀ : 0<x) :
    HasDerivAt (fun y : ℝ=>-(1/y)) (1/x^2) x ∧
      HasDerivAt (fun y : ℝ=> -Real.log y) (-(1/x)) x := by
  constructor
  · have A := ((hasDerivAt_inv x₀.ne').const_mul (-1:ℝ))
    simpa only [neg_one_mul,neg_neg,one_div] using A
  · have A := ((Real.hasDerivAt_log x₀.ne').const_mul (-1:ℝ))
    simpa only [neg_one_mul,one_div] using A

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_original_Gaussian_reread_after_true_Gamma_radius
#print axioms EMClassification.Tod4.actualNH_cancels_both_radial_parts_in_the_same_corotating_change
#print axioms EMClassification.Tod4.actualNH_true_radius_time_map_scalar_derivatives
