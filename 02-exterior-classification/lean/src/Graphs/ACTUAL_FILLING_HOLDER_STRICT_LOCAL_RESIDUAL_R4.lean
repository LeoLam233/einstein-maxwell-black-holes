import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_PHYSICAL_OPEN_R2
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Module.Basic

/-! The chart graph residual is a finite Hölder-algebra
expression in its exact pressure and written physical jets.
The inverse square-root is restricted to the genuine open
positive pressure range. Its cube gives the required
first-derivative factor, so no loss of a Hölder order occurs. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace ContinuousLinearMap
open scoped Topology BigOperators BoundedContinuousFunction
noncomputable section
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance fillingHolderHGroup (α : ℝ) : NormedAddCommGroup (actualGraphHolderSubmodule X α) :=
  (actualGraphHolderSubmodule X α).normedAddCommGroup

local instance fillingHolderHSpace (α : ℝ) : NormedSpace ℝ (actualGraphHolderSubmodule X α) :=
  Submodule.normedSpace (actualGraphHolderSubmodule X α)

def ActualFillingHasStrictHolderDerivative (α : ℝ) (u : E)
    (f : E→actualGraphHolderSubmodule X α) : Prop :=
  ∃ L : E→L[ℝ]actualGraphHolderSubmodule X α,HasStrictFDerivAt f L u

theorem actualFilling_strict_holder_product
    (α : ℝ) (u : E) (f g : E→actualGraphHolderSubmodule X α)
    (F : ActualFillingHasStrictHolderDerivative α u f)
    (G : ActualFillingHasStrictHolderDerivative α u g) :
    ActualFillingHasStrictHolderDerivative α u (fun y=>actualGraphHolderPairMul α (f y) (g y)) := by
  obtain ⟨L,LF⟩ := F
  obtain ⟨M,MG⟩ := G
  exact ⟨_,((actualGraphHolderPair_product_bilinear (X:=X) α).hasStrictFDerivAt (f u,g u)).comp u (LF.prodMk MG)⟩

theorem actualFilling_strict_holder_finite_sum {ι : Type*}
    (α : ℝ) (u : E) (f : ι→E→actualGraphHolderSubmodule X α)
    (s : Finset ι) (F : ∀ i∈s,ActualFillingHasStrictHolderDerivative α u (f i)) :
    ActualFillingHasStrictHolderDerivative α u (fun y=>∑ i∈s,f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,by simpa only [Finset.sum_empty] using (hasStrictFDerivAt_const (c:=(0:actualGraphHolderSubmodule X α)) u)⟩
  | @insert i s hi ih =>
    obtain ⟨L,HL⟩ := F i (Finset.mem_insert_self i s)
    obtain ⟨K,HK⟩ := ih (fun j hj=>F j (Finset.mem_insert_of_mem hj))
    have E : (fun y=>∑ j∈insert i s,f j y)=f i+(fun y=>∑ j∈s,f j y) := by
      funext y
      rw [Finset.sum_insert hi]
      rfl
    rw [E]
    exact ⟨L+K, HL.add HK⟩

theorem actualFilling_strict_holder_sum_two
    (α : ℝ) (u : E) (f g : E→actualGraphHolderSubmodule X α)
    (F : ActualFillingHasStrictHolderDerivative α u f)
    (G : ActualFillingHasStrictHolderDerivative α u g) :
    ActualFillingHasStrictHolderDerivative α u (fun y=>f y+g y) := by
  obtain ⟨L,LF⟩ := F
  obtain ⟨M,MG⟩ := G
  exact ⟨L+M,LF.add MG⟩

theorem actualFilling_strict_Holder_same_pressure_residual
    (α : ℝ) (α₀ : 0<α) (u : E) (d M η : ℝ) (d₀ : 0<d) (η₀ : 0<η)
    (P : E→actualGraphHolderSubmodule X α)
    (A DA DP : Fin 3→E→actualGraphHolderSubmodule X α)
    (ρ σ : actualGraphHolderSubmodule X α)
    (σR : ∀ x,σ.val.1 x= -(1/2:ℝ))
    (Ps : ActualFillingHasStrictHolderDerivative α u P)
    (As : ∀ i,ActualFillingHasStrictHolderDerivative α u (A i))
    (DAs : ∀ i,ActualFillingHasStrictHolderDerivative α u (DA i))
    (DPs : ∀ i,ActualFillingHasStrictHolderDerivative α u (DP i))
    (margin : ∀ x,d+η≤(P u).val.1 x ∧ (P u).val.1 x≤M-η) :
    ∃ R : E→actualGraphHolderSubmodule X α,ActualFillingHasStrictHolderDerivative α u R ∧
      ∀ᶠ y in 𝓝 u,∀ x,
        let r := (Real.sqrt ((P y).val.1 x))⁻¹
        (R y).val.1 x=ρ.val.1 x*(∑ i : Fin 3,
          ((DA i y).val.1 x*r + (A i y).val.1 x*((-(1/2:ℝ))*r^3)*(DP i y).val.1 x)) := by
  let H := actualGraphHolderSubmodule X α
  obtain ⟨Q,L,Qs,Qr⟩ := actualFilling_same_physical_pressure_holder_strict (X:=X) α α₀ d M d₀
  obtain ⟨J,JP⟩ := Ps
  let root : E→H := Q∘P
  let mul := actualGraphHolderPairMul (X:=X) α
  have Rs : ActualFillingHasStrictHolderDerivative α u root := by
    refine ⟨(actualFillingHolderMulCLM α (L (P u))).comp J,?_⟩
    change HasStrictFDerivAt (fun y=>Q (P y)) _ u
    exact (Qs (P u)).comp u JP
  have Cs (c : H) : ActualFillingHasStrictHolderDerivative α u (fun _=>c) :=
    ⟨0,hasStrictFDerivAt_const c u⟩
  let cube := fun y=>mul (mul (root y) (root y)) (root y)
  have cubeS : ActualFillingHasStrictHolderDerivative α u cube :=
    actualFilling_strict_holder_product α u _ _
      (actualFilling_strict_holder_product α u _ _ Rs Rs) Rs
  let Qp := fun y=>mul σ (cube y)
  have Qps : ActualFillingHasStrictHolderDerivative α u Qp :=
    actualFilling_strict_holder_product α u _ _ (Cs σ) cubeS
  let F := fun i y=>mul (DA i y) (root y)+mul (mul (A i y) (Qp y)) (DP i y)
  have FS (i : Fin 3) : ActualFillingHasStrictHolderDerivative α u (F i) :=
    actualFilling_strict_holder_sum_two α u _ _
      (actualFilling_strict_holder_product α u _ _ (DAs i) Rs)
      (actualFilling_strict_holder_product α u _ _
        (actualFilling_strict_holder_product α u _ _ (As i) Qps) (DPs i))
  let R := fun y=>mul ρ (∑ i : Fin 3,F i y)
  refine ⟨R,actualFilling_strict_holder_product α u _ _ (Cs ρ)
    (actualFilling_strict_holder_finite_sum α u F Finset.univ (fun i _=>FS i)),?_⟩
  filter_upwards [actualFilling_physical_pressure_margin_survives_parameter_jet α d M η η₀ P u
    JP.continuousAt margin] with y My
  intro x
  let r := (Real.sqrt ((P y).val.1 x))⁻¹
  have rR : (root y).val.1 x=r := (Qr (P y) x (My x)).1
  change (mul ρ (∑ i : Fin 3,F i y)).val.1 x = _
  rw [show (mul ρ (∑ i : Fin 3,F i y)).val.1 x=ρ.val.1 x*(∑ i : Fin 3,F i y).val.1 x from rfl]
  congr 1
  have sumR (s : Finset (Fin 3)) : (∑ i∈s,F i y).val.1 x = ∑ i∈s,(F i y).val.1 x := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert j s h ih =>
      rw [Finset.sum_insert h,Finset.sum_insert h]
      change (F j y).val.1 x+(∑ i∈s,F i y).val.1 x=_
      rw [ih]
  rw [sumR]
  apply Finset.sum_congr rfl
  intro i _
  change (DA i y).val.1 x*(root y).val.1 x+
    ((A i y).val.1 x*(σ.val.1 x*((root y).val.1 x*(root y).val.1 x*(root y).val.1 x)))*
      (DP i y).val.1 x=_
  rw [rR,σR]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_strict_holder_product
#print axioms EMClassification.Tod4.actualFilling_strict_Holder_same_pressure_residual