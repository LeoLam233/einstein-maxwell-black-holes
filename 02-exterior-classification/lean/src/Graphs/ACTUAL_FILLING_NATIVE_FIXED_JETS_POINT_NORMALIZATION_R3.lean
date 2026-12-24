import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_TRUE_NORMALIZED_HEIGHT_ENTERS_DOMAIN_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CLASSICAL_DRIFT_EXACT_R2

/-! Normalizing an actual compact height at one physical point
costs at most twice the supremum; the full Hölder seminorm,
same first and second written derivatives, and native equations
are unchanged. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B]

set_option maxHeartbeats 2700000 in
theorem actualFilling_native_written_fixed_jets_after_point_normalization
    (A : ActualFillingHolderAtlas B ι) (α C : ℝ) (C₀ : 0≤C) (x₀ : B)
    (u : B→ᵇℝ) (uB : ‖u‖≤C)
    (U : ∀ i,ContDiffOn ℝ 2 (u∘(A.chart i).symm) (A.chart i).target)
    (b₀ : ∀ i,ActualGraphLocalScalarHolderBound (A.core i) α C (u∘(A.chart i).symm))
    (b₁ : ∀ i j,ActualGraphLocalScalarHolderBound (A.core i) α C (graphDir (endUnitAxis j) (u∘(A.chart i).symm)))
    (b₂ : ∀ i j k,ActualGraphLocalScalarHolderBound (A.core i) α C
      (fun x=>graphCoreHessian (u∘(A.chart i).symm) x j k)) :
    ∃ v : ActualFillingNormalizedHolderDomain A α x₀,
      (∀ x,v.val.1 x=u x-u x₀) ∧
      (∀ i,ActualGraphLocalScalarHolderBound (A.core i) α (2*C) (v.val.1∘(A.chart i).symm)) ∧
      (∀ i j (y : A.core i),
        (actualFillingLocalHolderFirst (A.core i) α j (v.val.2 i).val).val.1 y=
          graphDir (endUnitAxis j) (u∘(A.chart i).symm) y.val) ∧
      (∀ i j k (y : A.core i),
        (actualFillingLocalHolderSecond (A.core i) α j k (v.val.2 i).val).val.1 y=
          graphCoreHessian (u∘(A.chart i).symm) y.val k j) ∧
      ∀ i y,y∈(A.chart i).target→
        (∀ j,graphDir (endUnitAxis j) (v.val.1∘(A.chart i).symm) y=graphDir (endUnitAxis j) (u∘(A.chart i).symm) y) ∧
        ∀ j k,graphCoreHessian (v.val.1∘(A.chart i).symm) y j k=
          graphCoreHessian (u∘(A.chart i).symm) y j k := by
  let z := u-BoundedContinuousFunction.const B (u x₀)
  have zR (x : B) : z x=u x-u x₀ := rfl
  have Z (i : ι) : z∘(A.chart i).symm=(fun y=>u ((A.chart i).symm y)-u x₀) := rfl
  have zC (i : ι) : ContDiffOn ℝ 2 (z∘(A.chart i).symm) (A.chart i).target := by
    rw [Z]
    exact (U i).sub contDiffOn_const
  have zB (i : ι) : ActualGraphLocalScalarHolderBound (A.core i) α (2*C) (z∘(A.chart i).symm) := by
    refine ⟨?_,?_⟩
    · intro y hy
      rw [Z]
      have h : |u x₀|≤C := by simpa only [←Real.norm_eq_abs] using (u.norm_coe_le_norm x₀).trans uB
      have q : |u ((A.chart i).symm y)|≤C := (b₀ i).1 y hy
      exact (abs_sub _ _).trans ((add_le_add q h).trans_eq (by ring))
    · intro y hy t ht
      rw [Z]
      change |(u ((A.chart i).symm y)-u x₀)-(u ((A.chart i).symm t)-u x₀)|≤_
      rw [sub_sub_sub_cancel_right]
      exact ((b₀ i).2 y hy t ht).trans
        (mul_le_mul_of_nonneg_right (by linarith only [C₀]) (Real.rpow_nonneg (norm_nonneg _) _))
  have dz (i : ι) (y : SpaceModel) (Y : y∈(A.chart i).target) (j : Ix3) :
      graphDir (endUnitAxis j) (z∘(A.chart i).symm) y=
        graphDir (endUnitAxis j) (u∘(A.chart i).symm) y := by
    rw [Z]
    exact actualFilling_same_chart_shift_by_constant_keeps_first_second _ _ _
      (((U i).contDiffAt ((A.chart i).open_target.mem_nhds Y)).differentiableAt (by norm_num)) j
  have hz (i : ι) (y : SpaceModel) (Y : y∈(A.chart i).target) (j k : Ix3) :
      graphCoreHessian (z∘(A.chart i).symm) y j k=
        graphCoreHessian (u∘(A.chart i).symm) y j k := by
    rw [Z]
    exact actualFilling_same_chart_shift_by_constant_keeps_hessian
      ⟨(A.chart i).target,(A.chart i).open_target⟩ _ _ ((U i).of_le (by norm_num)) y Y j k
  have dB (i : ι) (j : Ix3) :
      ActualGraphLocalScalarHolderBound (A.core i) α (2*C) (graphDir (endUnitAxis j) (z∘(A.chart i).symm)) := by
    refine ⟨fun y Y=>?_,fun y Y t T=>?_⟩
    · rw [dz i y (A.core_in_target i Y) j]
      exact ((b₁ i j).1 y Y).trans (by linarith only [C₀])
    · rw [dz i y (A.core_in_target i Y) j,dz i t (A.core_in_target i T) j]
      exact ((b₁ i j).2 y Y t T).trans
        (mul_le_mul_of_nonneg_right (by linarith only [C₀]) (Real.rpow_nonneg (norm_nonneg _) _))
  have hB (i : ι) (j k : Ix3) :
      ActualGraphLocalScalarHolderBound (A.core i) α (2*C)
        (fun y=>graphCoreHessian (z∘(A.chart i).symm) y j k) := by
    refine ⟨fun y Y=>?_,fun y Y t T=>?_⟩
    · change |graphCoreHessian (z∘(A.chart i).symm) y j k|≤2*C
      rw [hz i y (A.core_in_target i Y) j k]
      exact ((b₂ i j k).1 y Y).trans (by linarith only [C₀])
    · change |graphCoreHessian (z∘(A.chart i).symm) y j k-graphCoreHessian (z∘(A.chart i).symm) t j k|≤_
      rw [hz i y (A.core_in_target i Y) j k,hz i t (A.core_in_target i T) j k]
      exact ((b₂ i j k).2 y Y t T).trans
        (mul_le_mul_of_nonneg_right (by linarith only [C₀]) (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨v,vR,vr₁,vr₂⟩ := actualFilling_true_normalized_height_enters_fixed_native_Holder_carrier A α
    (2*C) (mul_nonneg (by norm_num) C₀) x₀ z (by rw [zR,sub_self]) zC zB dB hB
  refine ⟨v,fun x=>by rw [vR,zR],?_,?_,?_,?_⟩
  · rw [vR]
    exact zB
  · intro i j y
    exact (vr₁ i j y).trans (dz i y (A.core_in_target i y.property) j)
  · intro i j k y
    exact (vr₂ i j k y).trans (hz i y (A.core_in_target i y.property) k j)
  · intro i y Y
    rw [vR]
    exact ⟨dz i y Y,hz i y Y⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_written_fixed_jets_after_point_normalization
