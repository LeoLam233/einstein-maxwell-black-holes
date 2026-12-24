import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A genuine Banach carrier for the scalar Hölder spaces
used in the closed-filling implicit problem. A Hölder
function is coupled to its actual difference quotient
on the off-diagonal, with the original metric there. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology BoundedContinuousFunction
noncomputable section
variable (X : Type*) [MetricSpace X]

def ActualGraphHolderPairs := {q : X×X // q.1≠q.2}
instance : MetricSpace (ActualGraphHolderPairs X) :=
  inferInstanceAs (MetricSpace {q : X×X // q.1≠q.2})

abbrev ActualGraphHolderPairAmbient :=
  (X →ᵇ ℝ) × (ActualGraphHolderPairs X →ᵇ ℝ)

def actualGraphHolderCompatibility (α : ℝ) (p : ActualGraphHolderPairAmbient X)
    (q : ActualGraphHolderPairs X) : Prop :=
  p.2 q*(dist q.val.1 q.val.2)^α=p.1 q.val.1-p.1 q.val.2

def actualGraphHolderSubmodule (α : ℝ) : Submodule ℝ (ActualGraphHolderPairAmbient X) where
  carrier := {p |∀ q,actualGraphHolderCompatibility X α p q}
  zero_mem' := by intro q; simp [actualGraphHolderCompatibility]
  add_mem' := by
    intro p s H K q
    have h := H q
    have k := K q
    unfold actualGraphHolderCompatibility at h k ⊢
    change (p.2 q+s.2 q)*dist q.val.1 q.val.2^α=
      (p.1 q.val.1+s.1 q.val.1)-(p.1 q.val.2+s.1 q.val.2)
    rw [add_mul,h,k]
    ring
  smul_mem' := by
    intro a p H q
    have h := H q
    unfold actualGraphHolderCompatibility at h ⊢
    change (a*p.2 q)*dist q.val.1 q.val.2^α=a*p.1 q.val.1-a*p.1 q.val.2
    rw [mul_assoc,h,mul_sub]

theorem actualGraphHolder_submodule_isClosed (α : ℝ) :
    IsClosed (actualGraphHolderSubmodule X α : Set (ActualGraphHolderPairAmbient X)) := by
  let K := fun q : ActualGraphHolderPairs X => {p : ActualGraphHolderPairAmbient X |
    p.2 q*dist q.val.1 q.val.2^α=p.1 q.val.1-p.1 q.val.2}
  have e : (actualGraphHolderSubmodule X α : Set (ActualGraphHolderPairAmbient X))=⋂ q,K q := by
    ext p
    rw [Set.mem_iInter]
    rfl
  rw [e]
  apply isClosed_iInter
  intro q
  have B : Continuous (fun p : ActualGraphHolderPairAmbient X =>p.2 q) :=
    ((BoundedContinuousFunction.evalCLM (𝕜:=ℝ) q).continuous.comp continuous_snd)
  have C (x : X) : Continuous (fun p : ActualGraphHolderPairAmbient X =>p.1 x) :=
    ((BoundedContinuousFunction.evalCLM (𝕜:=ℝ) x).continuous.comp continuous_fst)
  exact isClosed_eq (B.mul continuous_const) ((C _).sub (C _))

instance actualGraphHolder_completeSpace (α : ℝ) : CompleteSpace (actualGraphHolderSubmodule X α) :=
  (actualGraphHolder_submodule_isClosed X α).completeSpace_coe

theorem actualGraphHolder_compatible_quotient_read (α : ℝ)
    (p : actualGraphHolderSubmodule X α) (q : ActualGraphHolderPairs X) :
    p.val.2 q=(p.val.1 q.val.1-p.val.1 q.val.2)/dist q.val.1 q.val.2^α := by
  have d : 0<dist q.val.1 q.val.2 := dist_pos.mpr q.property
  apply (eq_div_iff (Real.rpow_pos_of_pos d _).ne').mpr
  exact p.property q

theorem actualGraphHolder_carries_same_holder_seminorm (α : ℝ)
    (p : actualGraphHolderSubmodule X α) (x y : X) :
    |p.val.1 x-p.val.1 y|≤‖p‖*dist x y^α := by
  change |p.val.1 x-p.val.1 y|≤‖(p : ActualGraphHolderPairAmbient X)‖*dist x y^α
  rw [Prod.norm_def]
  by_cases h : x=y
  · rw [h,sub_self,abs_zero]
    exact mul_nonneg ((norm_nonneg p.val.1).trans (le_max_left _ _)) (Real.rpow_nonneg dist_nonneg _)
  · let q : ActualGraphHolderPairs X := ⟨(x,y),h⟩
    have E : p.val.2 q*dist x y^α=p.val.1 x-p.val.1 y := p.property q
    rw [←E,abs_mul,abs_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
    have P := (p.val.2.norm_coe_le_norm q).trans (le_max_right ‖p.val.1‖ ‖p.val.2‖)
    exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using P)
      (Real.rpow_nonneg dist_nonneg _)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphHolder_submodule_isClosed
#print axioms EMClassification.Tod4.actualGraphHolder_compatible_quotient_read
#print axioms EMClassification.Tod4.actualGraphHolder_carries_same_holder_seminorm
