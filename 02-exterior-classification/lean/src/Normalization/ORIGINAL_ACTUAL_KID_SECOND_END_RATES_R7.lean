import TOD2_NORM_KID_SECOND_DERIVATIVE_BUDGET
import TOD2_NORM_ORIGINAL_ACTUAL_KID_FIRST_EXACT_R2
import TOD2_NORM_ORIGINAL_ACTUAL_CUT_CONNECTION_RATES_R6
import TOD2_NORM_ORIGINAL_KID_ROWS_C1

/-! Upgrade the first actual Killing transport to two ordinary
derivatives on the original cut, once the absolute T,L prices
obtained by the zero-skew argument are supplied. -/
namespace EMClassification
open Set Filter Function
open scoped BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4280
set_option maxHeartbeats 2050000
local notation "E" => SpaceModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_original_actual_KID_second_end_bound
    (H : ClassificationInput (M:=M) (S:=S))
    (R K : ℝ) (K0 : 0≤K)
    (absolute : ∀x:E,R<‖x‖→
      let w := ‖x‖^(-1-H.selectedEnd.exponent:ℝ)
      let v := ‖x‖^(-2-H.selectedEnd.exponent:ℝ)
      (∀a:Ix4,|H.normOriginalGlobalKillingRows x a|≤K) ∧
      (∀a:Ix4,∀j:Ix3,|fderiv ℝ (fun y=>H.normOriginalGlobalKillingRows y a) x (endUnitAxis j)|≤K*w) ∧
      (∀a b:Ix4,∀j:Ix3,|fderiv ℝ (fun y=>H.normOriginalGlobalKillingSkew y a b) x (endUnitAxis j)|≤K*v)) :
    ∃R'≥max (max H.R 1) R,∃C≥0,∀x:E,R'<‖x‖→∀i j:Ix3,∀a:Ix4,
      |fderiv ℝ (fun y=>fderiv ℝ (fun z=>H.normOriginalGlobalKillingRows z a) y (endUnitAxis i))
        x (endUnitAxis j)|≤C*‖x‖^(-2-H.selectedEnd.exponent:ℝ) := by
  obtain ⟨R₁,r₁,exactD⟩ := H.norm_original_actual_KID_first_exact
  obtain ⟨R₂,r₂,A,hA,B,hB,conn⟩ := H.norm_original_full_cut_conn_rates
  obtain ⟨R₃,_,reg⟩ := H.norm_original_KID_rows_are_C1
  let R' := max (max (max H.R 1) R) (max R₁ (max R₂ R₃))
  refine ⟨R',le_max_left _ _,K*(1+4*B+4*A),by positivity,?_⟩
  intro x hx i j a
  let α := H.selectedEnd.exponent
  let T := H.normOriginalGlobalKillingRows
  let L := fun y=>H.normOriginalGlobalKillingSkew y i.succ a
  let C := fun y k=>normOriginalCutConnCoeff H.endMetric H.endSecond y i a k
  let r := ‖x‖
  let w := r^(-1-α:ℝ)
  let v := r^(-2-α:ℝ)
  have sR : R<r := ((le_max_right (max H.R 1) R).trans (le_max_left _ _)).trans_lt hx
  have b₁ : R₁<r := ((le_max_left R₁ (max R₂ R₃)).trans (le_max_right _ _)).trans_lt hx
  have b₂ : R₂<r := (((le_max_left R₂ R₃).trans (le_max_right R₁ _)).trans (le_max_right _ _)).trans_lt hx
  have b₃ : R₃<r := (((le_max_right R₂ R₃).trans (le_max_right R₁ _)).trans (le_max_right _ _)).trans_lt hx
  have one : 1≤r := ((le_max_right H.R 1).trans r₁).trans b₁.le
  have W := (norm_original_AF_power_products r α one H.selectedEnd.af.1)
  have same : (fun y=>fderiv ℝ (fun z=>T z a) y (endUnitAxis i))=ᶠ[𝓝 x]
      (fun y=>L y+∑k,C y k*T y k) := by
    have O : IsOpen {y:E | R₁<‖y‖} := isOpen_lt continuous_const continuous_norm
    exact (O.eventually_mem b₁).mono (fun y hy=>exactD y hy i a)
  have dL : DifferentiableAt ℝ L x := (reg x b₃ i.succ a).2.differentiableAt (by decide)
  have dT (k : Ix4) : DifferentiableAt ℝ (fun y=>T y k) x :=
    (reg x b₃ k 0).1.differentiableAt (by decide)
  have D := norm_actual_KID_second_derivative_scalar_budget (fun y=>T y a) L C T
    x (endUnitAxis i) (endUnitAxis j) same dL (fun k=>(conn x b₂ i j a k).1) dT
    (A*w) (B*v) K (K*w) (K*v) (by positivity) (by positivity)
    ((absolute x sR).2.2 i.succ a j) (fun k=>(conn x b₂ i j a k).2.1)
    (fun k=>(conn x b₂ i j a k).2.2) (absolute x sR).1 (fun k=>(absolute x sR).2.1 k j)
  refine D.trans ?_
  change K*v+4*(B*v*K+A*w*(K*w))≤K*(1+4*B+4*A)*v
  have Z : 0≤A*K*(v-w^2) := mul_nonneg (mul_nonneg hA.le K0) (sub_nonneg.mpr W.2.2)
  nlinarith only [Z]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_original_actual_KID_second_end_bound

