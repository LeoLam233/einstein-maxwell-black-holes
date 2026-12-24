import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_SMOOTH_JETS_ENTER_EXACT_CORE_R4
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_TRUE_GLOBAL_C2_FROM_CARRIER_R3

/-! A single physical point-normalized height with genuine
written C² and the fixed Hölder prices enters the actual
closed carrier together with its own first and second slots.
This is used on the same compact variational approximants. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric
open scoped Topology ContDiff Manifold BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B]

theorem actualFilling_true_normalized_height_enters_fixed_native_Holder_carrier
    (A : ActualFillingHolderAtlas B ι) (α C : ℝ) (C₀ : 0≤C)
    (x₀ : B) (u : B→ᵇℝ) (u₀ : u x₀=0)
    (UC : ∀ i,ContDiffOn ℝ 2 (u∘(A.chart i).symm) (A.chart i).target)
    (B₀ : ∀ i,ActualGraphLocalScalarHolderBound (A.core i) α C (u∘(A.chart i).symm))
    (B₁ : ∀ i j,ActualGraphLocalScalarHolderBound (A.core i) α C (graphDir (endUnitAxis j) (u∘(A.chart i).symm)))
    (B₂ : ∀ i j k,ActualGraphLocalScalarHolderBound (A.core i) α C
      (fun x=>graphCoreHessian (u∘(A.chart i).symm) x j k)) :
    ∃ v : ActualFillingNormalizedHolderDomain A α x₀,
      v.val.1=u ∧
      (∀ i j (y : A.core i),(actualFillingLocalHolderFirst (A.core i) α j (v.val.2 i).val).val.1 y=
        graphDir (endUnitAxis j) (u∘(A.chart i).symm) y.val) ∧
      ∀ i j k (y : A.core i),(actualFillingLocalHolderSecond (A.core i) α j k (v.val.2 i).val).val.1 y=
        graphCoreHessian (u∘(A.chart i).symm) y.val k j := by
  classical
  have V (i : ι) :=
    actualFilling_true_smooth_chart_jet_enters_closed_core
      (⟨(A.chart i).target,(A.chart i).open_target⟩ : Opens SpaceModel) (A.core_in_target i)
      α C C₀ (u∘(A.chart i).symm) (UC i) (B₀ i) (B₁ i) (B₂ i)
  choose v v₀ v₁ v₂ using V
  let U : ActualFillingNormalizedHolderDomain A α x₀ := ⟨(u,v),by
    intro s
    rcases s with s|_
    · rcases s with ⟨i,y⟩
      change u ((A.chart i).symm y.val)-(v i).val.1.val.1 y=0
      rw [v₀,Function.comp_apply,sub_self]
    · exact u₀⟩
  exact ⟨U,rfl,v₁,v₂⟩

theorem actualFilling_same_chart_shift_by_constant_keeps_first_second
    (q : SpaceModel→ℝ) (c : ℝ) (x : SpaceModel)
    (D : DifferentiableAt ℝ q x) :
    ∀ i,graphDir (endUnitAxis i) (fun y=>q y-c) x=graphDir (endUnitAxis i) q x := by
  intro i
  change (fderiv ℝ (q-(fun _=>c)) x) (endUnitAxis i)=(fderiv ℝ q x) (endUnitAxis i)
  rw [(D.hasFDerivAt.sub (hasFDerivAt_const (𝕜:=ℝ) c x)).fderiv,sub_zero]

theorem actualFilling_same_chart_shift_by_constant_keeps_hessian
    (O : Opens SpaceModel) (q : SpaceModel→ℝ) (c : ℝ)
    (D : ContDiffOn ℝ 1 q O) (x : SpaceModel) (X : x∈O) :
    ∀ i j,graphCoreHessian (fun y=>q y-c) x i j=graphCoreHessian q x i j := by
  intro i j
  have E : graphDir (endUnitAxis j) (fun y=>q y-c)=ᶠ[𝓝 x] graphDir (endUnitAxis j) q :=
    (O.isOpen.eventually_mem X).mono (fun y hy=>
      actualFilling_same_chart_shift_by_constant_keeps_first_second q c y
        ((D.contDiffAt (O.isOpen.mem_nhds hy)).differentiableAt (by norm_num)) j)
  change (fderiv ℝ (graphDir (endUnitAxis j) (fun y=>q y-c)) x) (endUnitAxis i)=_
  rw [E.fderiv_eq]
  rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_true_normalized_height_enters_fixed_native_Holder_carrier
#print axioms EMClassification.Tod4.actualFilling_same_chart_shift_by_constant_keeps_hessian