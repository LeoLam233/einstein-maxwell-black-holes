import TOD4_GRAPH_ACTUAL_HOLDER_COMPOSE_STRICT_R13
import TOD4_GRAPH_ACTUAL_HOLDER_COMPACT_SCALAR_INPUTS
import TOD4_GRAPH_ACTUAL_PRESSURE_ROOT_SMOOTH_EXTENSION_R4

/-! The pressure factor of the actual graph flux has a strict
Hölder derivative on the physical margin. Its dummy extension
outside that margin never changes the original values or any
scalar derivative at an admissible pressure. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
variable {X : Type*} [MetricSpace X]

theorem actualFilling_compact_physical_holder_superposition
    (α : ℝ) (α₀ : 0<α) (F : ℝ→ℝ) (FC : ContDiff ℝ ∞ F) (FS : HasCompactSupport F) :
    let H := actualGraphHolderSubmodule X α
    ∃ Q R : H→H,
      (∀ u,HasStrictFDerivAt (𝕜:=ℝ) Q (actualFillingHolderMulCLM α (R u)) u) ∧
      (∀ u x,(Q u).val.1 x=F (u.val.1 x)) ∧
      ∀ u x,(R u).val.1 x=actualFillingScalarD F (u.val.1 x) := by
  intro H
  obtain ⟨K,K₀,M,M₀,L,L₀,DF,Dg,gc,g'C,FX,gX,bound,lip⟩ :=
    actualFilling_compact_smooth_scalar_strict_inputs F FC FS
  exact ⟨actualFillingHolderComp α F FC.continuous K K₀ FX,
    actualFillingHolderComp α (actualFillingScalarD F) gc M M₀ gX,
    fun u=>actualFillingHolder_comp_strict_derivative α α₀ F _ _ DF Dg FC.continuous gc g'C
      K M L K₀ M₀ L₀ FX gX bound lip u,fun _ _=>rfl,fun _ _=>rfl⟩

theorem actualFilling_same_physical_pressure_holder_strict
    (α : ℝ) (α₀ : 0<α) (d M : ℝ) (d₀ : 0<d) :
    let H := actualGraphHolderSubmodule X α
    ∃ Q R : H→H,
      (∀ u,HasStrictFDerivAt (𝕜:=ℝ) Q (actualFillingHolderMulCLM α (R u)) u) ∧
      ∀ u x,u.val.1 x∈Ioo d M →
        (Q u).val.1 x=(Real.sqrt (u.val.1 x))⁻¹ ∧
        HasDerivAt (fun y=>(Real.sqrt y)⁻¹) ((R u).val.1 x) (u.val.1 x) := by
  intro H
  let F := actualGraphPressureRootExtension d M
  obtain ⟨C,S,E⟩ := actualGraph_pressure_root_on_same_range d M d₀
  obtain ⟨Q,R,hQ,rQ,rR⟩ := actualFilling_compact_physical_holder_superposition (X:=X) α α₀ F C S
  refine ⟨Q,R,hQ,fun u x h=>?_⟩
  let a := u.val.1 x
  have ep : (fun y=>(Real.sqrt y)⁻¹)=ᶠ[𝓝 a] F :=
    (isOpen_Ioo.eventually_mem h).mono (fun y hy=>(E (Ioo_subset_Icc_self hy)).symm)
  refine ⟨(rQ u x).trans (E (Ioo_subset_Icc_self h)),?_⟩
  have D := (actualFilling_scalar_derivative_same F C S).2.2 a
  rw [rR u x]
  exact D.congr_of_eventuallyEq ep

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_compact_physical_holder_superposition
#print axioms EMClassification.Tod4.actualFilling_same_physical_pressure_holder_strict
