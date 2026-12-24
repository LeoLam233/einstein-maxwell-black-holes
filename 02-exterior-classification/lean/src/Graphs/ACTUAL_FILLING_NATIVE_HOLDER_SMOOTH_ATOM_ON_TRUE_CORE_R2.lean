import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_WINDOW_PRODUCTION_AND_DENSITY
import TOD4_GRAPH_ACTUAL_HOLDER_BANACH_BUNDLE_R5

/-! Each actual metric coefficient and its first axis derivative
enters the genuine large-Hölder algebra on one fixed positive
core. No extension or norm-density premise is imposed on the
closed-chart data. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
noncomputable section

theorem actualFilling_pack_smooth_atom_on_same_spatial_core
    (O : Opens SpaceModel) (z : SpaceModel) (r α : ℝ)
    (r₁ : r≤1/2) (α₀ : 0<α) (α₁ : α≤1) (C : closedBall z r⊆O)
    (f : SpaceModel→ℝ) (S : ContDiffOn ℝ 1 f O) :
    ∃ F : actualGraphHolderSubmodule (closedBall z r) α,∀ x : closedBall z r,F.val.1 x=f x.val := by
  let B := closedBall z r
  obtain ⟨M,_,H⟩ := actualGraph_Holder_coefficient_from_smooth_actual_range B B
    (isCompact_closedBall _ _) (convex_closedBall _ _) id f
    (fun y Y=>S.contDiffAt (O.isOpen.mem_nhds (C Y))) α 1 α₀ α₁ zero_le_one
    (fun _ Y=>Y) (actualGraph_compact_ball_diameter_at_most_one z r r₁) (fun _ _ _ _=>by simp)
  let q := fun x : B=>f x.val
  have c : Continuous q := continuousOn_iff_continuous_domRestrict.mp (S.continuousOn.mono C)
  let F := actualGraphHolderBundle α q c M M (fun x=>H.1 _ x.property) (fun x y=>by
    change |f x.val-f y.val|≤M*(dist x.val y.val)^α
    simpa only [←dist_eq_norm,Function.comp_apply,id_eq] using H.2 x.val x.property y.val y.property)
  exact ⟨F,fun x=>actualGraphHolderBundle_value α q c M M _ _ x⟩

theorem actualFilling_pack_true_first_jet_coefficients_of_smooth_scalar
    (O : Opens SpaceModel) (z : SpaceModel) (r α : ℝ)
    (r₁ : r≤1/2) (α₀ : 0<α) (α₁ : α≤1) (C : closedBall z r⊆O)
    (f : SpaceModel→ℝ) (S : ContDiffOn ℝ 2 f O) :
    (∃ F : actualGraphHolderSubmodule (closedBall z r) α,∀ x : closedBall z r,F.val.1 x=f x.val) ∧
    ∀ i : Ix3,∃ D : actualGraphHolderSubmodule (closedBall z r) α,∀ x : closedBall z r,
      D.val.1 x=chartDirectional (endUnitAxis i) f x.val := by
  refine ⟨actualFilling_pack_smooth_atom_on_same_spatial_core O z r α r₁ α₀ α₁ C f
    (S.of_le (by norm_num)),?_⟩
  intro i
  exact actualFilling_pack_smooth_atom_on_same_spatial_core O z r α r₁ α₀ α₁ C _
    ((S.fderiv_of_isOpen O.isOpen (m:=1) (by norm_num)).clm_apply contDiffOn_const)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_pack_true_first_jet_coefficients_of_smooth_scalar