import DOC_ACTUAL_FLOWBOX_ZERO_OPEN_EMBEDDING_R2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Set
open scoped Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualFlowboxTransverse_finrank
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (i : Fin 4)
    (hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0) :
    Module.finrank ℝ (actualFlowboxCoordinate i).ker = 3 := by
  let ℓ := actualFlowboxCoordinate i
  let w := H.actualFlowboxChartVelocity x
  have hsurj : Function.Surjective ℓ.toLinearMap := by
    intro r
    refine ⟨(r / ℓ w) • w, ?_⟩
    change ℓ ((r / ℓ w) • w) = r
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hi]
  have h := LinearMap.finrank_range_add_finrank_ker ℓ.toLinearMap
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h
  have h4 : Module.finrank ℝ SpaceTimeModel = 4 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have h1 : Module.finrank ℝ ℝ = 1 := by simp
  rw [h4, h1] at h
  change Module.finrank ℝ ℓ.ker = 3
  exact Nat.add_left_cancel (show 1 + Module.finrank ℝ ℓ.ker = 1 + 3 from h)

noncomputable def ClassificationInput.actualFlowboxTransverseEquiv
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (i : Fin 4)
    (hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0) :
    (actualFlowboxCoordinate i).ker ≃L[ℝ] SpaceModel :=
  (LinearEquiv.ofFinrankEq ((actualFlowboxCoordinate i).ker) SpaceModel (by
    rw [H.actualFlowboxTransverse_finrank x i hi]
    change 3 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
    rw [finrank_euclideanSpace, Fintype.card_fin])).toContinuousLinearEquiv

theorem ClassificationInput.actualFlowboxZeroSlice_zero
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (i : Fin 4) :
    H.actualFlowboxZeroSlice x i 0 = x := by
  classical
  have h := (extChartAt STModel x.val).left_inv (mem_extChartAt_source x.val)
  have hz : ((0 : (actualFlowboxCoordinate i).ker) : SpaceTimeModel) = 0 := rfl
  have h0 : (extChartAt STModel x.val).symm
      (extChartAt STModel x.val x.val + ((0 : (actualFlowboxCoordinate i).ker) : SpaceTimeModel)) = x.val := by
    rw [hz, add_zero]
    exact h
  have hm : (extChartAt STModel x.val).symm
      (extChartAt STModel x.val x.val + ((0 : (actualFlowboxCoordinate i).ker) : SpaceTimeModel)) ∈ H.outside :=
    h0.symm ▸ x.property
  apply Subtype.ext
  simpa only [ClassificationInput.actualFlowboxZeroSlice, dite_eq_left hm] using h0
end EMClassification

#print axioms EMClassification.ClassificationInput.actualFlowboxTransverse_finrank
#print axioms EMClassification.ClassificationInput.actualFlowboxTransverseEquiv
#print axioms EMClassification.ClassificationInput.actualFlowboxZeroSlice_zero
