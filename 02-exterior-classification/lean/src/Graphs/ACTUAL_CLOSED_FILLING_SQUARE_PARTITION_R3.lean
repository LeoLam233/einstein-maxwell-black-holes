import TOD4_GRAPH_ACTUAL_CLOSED_FILLING_SMOOTH_PARTITION_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Square partition for the actual filling gradients.
A bounded number of real coordinate derivatives can be
placed in a fixed Hilbert direct sum without assuming
that the true tangent bundle has a global coordinate frame. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

theorem actualGraph_closed_filling_square_partition
    {ι : Type*} [DecidableEq ι] (N : Finset ι) (χ : ι→B→ℝ)
    (c : ∀ i∈N,ContMDiff CutModel 𝓘(ℝ) ∞ (χ i))
    (unit : ∀ x,∑ i∈N,χ i x=1) :
    ∃ β : ι→B→ℝ,(∀ i∈N,ContMDiff CutModel 𝓘(ℝ) ∞ (β i) ∧
      tsupport (β i)⊆tsupport (χ i)) ∧ ∀ x,∑ i∈N,(β i x)^2=1 := by
  let S := fun x=>∑ i∈N,(χ i x)^2
  have S₀ (x : B) : 0<S x := by
    obtain ⟨i,hi,nonzero⟩ : ∃ i∈N,χ i x≠0 := by
      by_contra! h
      have Z : (∑ i∈N,χ i x)=0 := Finset.sum_eq_zero h
      rw [unit] at Z
      exact one_ne_zero Z
    exact (sq_pos_of_ne_zero nonzero).trans_le (Finset.single_le_sum (fun j _=>sq_nonneg (χ j x)) hi)
  have sC : ContMDiff CutModel 𝓘(ℝ) ∞ S := by
    have aux (T : Finset ι) (hT : T⊆N) :
        ContMDiff CutModel 𝓘(ℝ) ∞ (fun x=>∑ i∈T,(χ i x)^2) := by
      induction T using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (contMDiff_const :
          ContMDiff CutModel 𝓘(ℝ) ∞ (fun _ : B=>(0:ℝ)))
      | @insert i T hi ih =>
        simp only [Finset.sum_insert hi]
        exact ((c i (hT (Finset.mem_insert_self ..))).pow _).add
          (ih (fun j hj=>hT (Finset.mem_insert_of_mem hj)))
    exact aux N Subset.rfl
  have hroot (x : B) : 0<Real.sqrt (S x) := Real.sqrt_pos.mpr (S₀ x)
  have rootC : ContMDiff CutModel 𝓘(ℝ) ∞ (fun x=>Real.sqrt (S x)) := by
    intro x
    have H : ContMDiffAt CutModel 𝓘(ℝ) ∞ S x := sC x
    have Y : ContDiffAt ℝ ∞ Real.sqrt (S x) := Real.contDiffAt_sqrt (S₀ x).ne'
    rw [←contMDiffAt_iff_contDiffAt] at Y
    exact Y.comp x H
  let β := fun i x=>χ i x/Real.sqrt (S x)
  refine ⟨β,?_,?_⟩
  · intro i hi
    have C' : ContMDiff CutModel 𝓘(ℝ) ∞ (fun x=>(Real.sqrt (S x))⁻¹) := by
      intro x
      have H : ContMDiffAt CutModel 𝓘(ℝ) ∞ (fun x=>Real.sqrt (S x)) x := rootC x
      have Y : ContDiffAt ℝ ∞ (fun z : ℝ=>z⁻¹) (Real.sqrt (S x)) := contDiffAt_id.inv (hroot x).ne'
      rw [←contMDiffAt_iff_contDiffAt] at Y
      exact Y.comp x H
    refine ⟨?_,?_⟩
    · change ContMDiff CutModel 𝓘(ℝ) ∞ (fun x=>χ i x / Real.sqrt (S x))
      simp only [div_eq_mul_inv]
      exact (c i hi).mul C'
    · apply closure_mono
      intro x hx h
      exact hx (by change χ i x / Real.sqrt (S x)=0; rw [show χ i x=0 from h,zero_div])
  · intro x
    change (∑ i∈N,(χ i x/Real.sqrt (S x))^2)=1
    simp only [div_pow,Real.sq_sqrt (S₀ x).le]
    rw [←Finset.sum_div]
    exact div_self (S₀ x).ne'

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_closed_filling_square_partition
