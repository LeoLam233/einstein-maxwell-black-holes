import TOD6_HORIZON_ACTUAL_CORNER_TRANSLATED_WHOLE_PHYSICAL_GAMMA
import TOD6_HORIZON_ACTUAL_WEDGE_GRAPH_ROW_NORMS

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- One true chart ball controls the two original height evaluations
of the same full connection. Only the vertical height difference
occurs in the connection difference bound. -/
theorem ClassificationInput.actual_corner_translated_gamma_uniform_two_heights
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (z : SpaceTimeModel) (F : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (P Q : SpaceModel → ℝ) (U : Set SpaceModel) (B : Set SpaceTimeModel)
    (hB : B ⊆ (extChartAt STModel p).target)
    (hIn : ∀ x ∈ U, ∀ b ∈ ({P,Q}:Set (SpaceModel → ℝ)), z+normWedgeGraph F b x ∈ B)
    (K : NNReal)
    (hNorm : ∀ z ∈ B, ‖chartGamma (coordTensor H.g p) z‖ ≤ K)
    (hLip : LipschitzOnWith K (chartGamma (coordTensor H.g p)) B) :
    let G := nullFluxBoxMetric (coordTensor H.g p) z (ContinuousLinearEquiv.refl ℝ SpaceTimeModel)
    ∃ C : NNReal,
      (∀ x ∈ U, ∀ b ∈ ({P,Q}:Set (SpaceModel → ℝ)), ‖chartGamma G (normWedgeGraph F b x)‖ ≤ C) ∧
      ∀ x ∈ U, ‖chartGamma G (normWedgeGraph F P x)-chartGamma G (normWedgeGraph F Q x)‖ ≤
        (C:ℝ)*|P x-Q x| := by
  dsimp only
  let n : NNReal := ‖F.toContinuousLinearMap‖₊
  let C : NNReal := K+K*n
  have hCP : (K:ℝ) ≤ C := by exact_mod_cast le_add_of_nonneg_right (show (0:NNReal) ≤ K*n by positivity)
  have hCQ : (K:ℝ)*‖F.toContinuousLinearMap‖ ≤ C := by
    change (K:ℝ)*‖F.toContinuousLinearMap‖ ≤ (K:ℝ)+(K:ℝ)*‖F.toContinuousLinearMap‖
    exact le_add_of_nonneg_left K.property
  refine ⟨C,?_,?_⟩
  · intro x hx b hb
    have hHere := hIn x hx b hb
    rw [H.actual_corner_translation_reads_whole_physical_gamma p z _ (hB hHere)]
    exact (hNorm _ hHere).trans hCP
  · intro x hx
    have hP := hIn x hx P (by simp only [mem_insert_iff,true_or])
    have hQ := hIn x hx Q (by simp only [mem_insert_iff,mem_singleton_iff,or_true])
    rw [H.actual_corner_translation_reads_whole_physical_gamma p z _ (hB hP),
      H.actual_corner_translation_reads_whole_physical_gamma p z _ (hB hQ)]
    have hDist := hLip.dist_le_mul _ hP _ hQ
    rw [dist_eq_norm,dist_eq_norm,add_sub_add_left_eq_sub] at hDist
    have hGap : normWedgeGraph F P x - normWedgeGraph F Q x = F (P x-Q x,0) := by
      change F (P x,x)-F (Q x,x) = F (P x-Q x,0)
      rw [←map_sub,Prod.sub_def,sub_self]
    rw [hGap] at hDist
    refine hDist.trans ?_
    have hEst := F.toContinuousLinearMap.le_opNorm (P x-Q x,(0:SpaceModel))
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs] at hEst
    exact (mul_le_mul_of_nonneg_left hEst K.property).trans
      (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hCQ (abs_nonneg _))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_corner_translated_gamma_uniform_two_heights
