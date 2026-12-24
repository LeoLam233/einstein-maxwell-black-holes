import TOD2_NORM_KILLING_SKEW_LITERAL_SCALAR_PRICE
import TOD2_NORM_PHYSICAL_FRAME_TRACE_R5

/-! C30R L355–359: the second actual Killing transport read
depends on precisely one Rm term times T and two frame
connection terms times ∇T. No coordinate frame is varied
between the input and the derivative. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4250
set_option maxHeartbeats 1000000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem norm_cut_actual_killing_skew_budget
    (G : Cov2) (j N : E→F) (T : F→F) (x : E)
    (i : Ix3) (a b : Ix4) (M : MetricConnectionAt G (j x))
    (hj : ContDiffAt ℝ (1+1) j x) (hN : DifferentiableAt ℝ N x)
    (hT : ContDiffAt ℝ (1+1) T (j x)) (kill : normKillingNear G T (j x))
    (A R S U : ℝ) (hA : 0≤A) (hU : 0≤U)
    (v : Ix4→ℝ) (C : Ix4→Ix4→ℝ)
    (upper : T (j x)=∑k,v k • normCutWrittenFrame j N x k)
    (upperPrice : ∀k,|v k|≤U)
    (conn : ∀k:Ix4,normCutPullNabla G j (fun y=>normCutWrittenFrame j N y k) x (endUnitAxis i)=
      ∑l,C k l • normCutWrittenFrame j N x l)
    (connPrice : ∀k l:Ix4,|C k l|≤A)
    (skew : ∀k l:Ix4,|normCutKillingSkew G j N T x k l|≤S)
    (curv : ∀k l p q:Ix4,
      |normLowerCurvature G (j x) (normCutWrittenFrame j N x k) (normCutWrittenFrame j N x l)
        (normCutWrittenFrame j N x p) (normCutWrittenFrame j N x q)|≤R) :
    |fderiv ℝ (fun y=>normCutKillingSkew G j N T y a b) x (endUnitAxis i)|≤6*U*R+8*A*S := by
  let e := normCutWrittenFrame j N x
  let V := T (j x)
  let E₁ (k : Ix4) := normCutPullNabla G j (fun y=>normCutWrittenFrame j N y k) x (endUnitAxis i)
  have c₁ := norm_cut_actual_killing_skew_connection_left G j N T x b (E₁ a) (C a) (conn a) A S hA
      (connPrice a) (fun k=>skew k b)
  have c₂ := norm_cut_actual_killing_skew_connection_right G j N T x a (E₁ b) (C b) (conn b) A S hA
      (connPrice b) (skew a)
  have rr (k l p : Ix4) :=
    norm_curvature_actual_third_expanded_budget G (j x) e V v upper U R hU upperPrice k l p (fun n=>curv k l n p)
  have q₀ := rr i.succ a b
  have q₁ := rr a b i.succ
  have q₂ := rr b i.succ a
  simp only [normLowerCurvature,e,V,normCutWrittenFrame,Fin.cases_succ] at q₀ q₁ q₂
  simp only [E₁,normCutWrittenFrame] at c₁ c₂
  have raw := norm_cut_killing_skew_literal_scalar_price G j N T x i a b M hj hN hT kill A U R S
  simp only [normCutWrittenFrame] at raw
  exact raw q₀ q₁ q₂ c₁ c₂

end
end EMClassification
#print axioms EMClassification.norm_cut_actual_killing_skew_budget

