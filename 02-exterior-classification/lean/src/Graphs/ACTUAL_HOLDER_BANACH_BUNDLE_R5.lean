import TOD4_GRAPH_ACTUAL_HOLDER_BANACH_PAIR_R3
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Assemble a genuine scalar Hölder function into the same
complete graph carrier, with its actual off-diagonal quotient.
This is used for nonlinear coefficient composition and smooth
approximants, not a surrogate seminorm. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology BoundedContinuousFunction
noncomputable section
variable {X : Type*} [MetricSpace X]

def actualGraphHolderBundle (α : ℝ) (u : X→ℝ) (uC : Continuous u)
    (A B : ℝ)
    (v : ∀ x,|u x|≤A)
    (h : ∀ x y,|u x-u y|≤B*dist x y^α) : actualGraphHolderSubmodule X α := by
  let q := fun z : ActualGraphHolderPairs X=> (u z.val.1-u z.val.2)/dist z.val.1 z.val.2^α
  have Q (z : ActualGraphHolderPairs X) : 0<dist z.val.1 z.val.2^α :=
    Real.rpow_pos_of_pos (dist_pos.mpr z.property) _
  have qc : Continuous q := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have c₁ : ContinuousAt (fun z : ActualGraphHolderPairs X=>z.val.1) z :=
      (continuous_fst.comp continuous_subtype_val).continuousAt
    have c₂ : ContinuousAt (fun z : ActualGraphHolderPairs X=>z.val.2) z :=
      (continuous_snd.comp continuous_subtype_val).continuousAt
    have cD : ContinuousAt (fun q : ActualGraphHolderPairs X=>dist q.val.1 q.val.2) z := c₁.dist c₂
    have D := cD.rpow_const (p:=α) (Or.inl (dist_pos.mpr z.property).ne')
    exact ((uC.continuousAt.comp c₁).sub (uC.continuousAt.comp c₂)).div D (Q z).ne'
  have qB (z : ActualGraphHolderPairs X) : |q z|≤B := by
    dsimp [q]
    rw [abs_div,abs_of_pos (Q z)]
    exact (div_le_iff₀ (Q z)).mpr (h z.val.1 z.val.2)
  let U : X→ᵇℝ := BoundedContinuousFunction.mkOfBound ⟨u,uC⟩ (2*A) (fun x y=>by
    rw [Real.dist_eq]
    exact (abs_sub (u x) (u y)).trans ((add_le_add (v x) (v y)).trans_eq (by ring)))
  let W : ActualGraphHolderPairs X→ᵇℝ := BoundedContinuousFunction.mkOfBound ⟨q,qc⟩ (2*B) (fun x y=>by
    rw [Real.dist_eq]
    exact (abs_sub (q x) (q y)).trans ((add_le_add (qB x) (qB y)).trans_eq (by ring)))
  refine ⟨(U,W),fun z=>?_⟩
  change (u z.val.1-u z.val.2)/dist z.val.1 z.val.2^α*dist z.val.1 z.val.2^α=u z.val.1-u z.val.2
  exact div_mul_cancel₀ _ (Q z).ne'

theorem actualGraphHolderBundle_value (α : ℝ) (u : X→ℝ) (uC : Continuous u)
    (A B : ℝ) (v : ∀ x,|u x|≤A) (h : ∀ x y,|u x-u y|≤B*dist x y^α) (x : X) :
    (actualGraphHolderBundle α u uC A B v h).val.1 x=u x := rfl

theorem actualGraphHolderPointwise_norm_from_same_prices
    (α : ℝ) (u : actualGraphHolderSubmodule X α) (A B : ℝ) (A₀ : 0≤A) (B₀ : 0≤B)
    (v : ∀ x,|u.val.1 x|≤A)
    (h : ∀ x y,|u.val.1 x-u.val.1 y|≤B*dist x y^α) :
    ‖u‖≤max A B := by
  have P : ‖u.val.1‖≤A := (BoundedContinuousFunction.norm_le A₀).mpr (fun x=>by simpa only [Real.norm_eq_abs] using v x)
  have Q : ‖u.val.2‖≤B := by
    apply (BoundedContinuousFunction.norm_le B₀).mpr
    intro z
    have s := Real.rpow_pos_of_pos (dist_pos.mpr z.property) α
    rw [Real.norm_eq_abs,actualGraphHolder_compatible_quotient_read X α u z,abs_div,abs_of_pos s]
    exact (div_le_iff₀ s).mpr (h z.val.1 z.val.2)
  change ‖u.val‖≤_
  rw [Prod.norm_def]
  exact max_le_max P Q

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphHolderBundle_value
#print axioms EMClassification.Tod4.actualGraphHolderPointwise_norm_from_same_prices

