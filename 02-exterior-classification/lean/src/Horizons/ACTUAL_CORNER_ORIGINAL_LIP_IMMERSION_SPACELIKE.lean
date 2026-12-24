import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_METRIC_JOINT_NULL_POSITIVE_R2
import TOD6_HORIZON_ACTUAL_CORNER_LIP_TANGENT_BOTH_COVECTORS_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The actual immersed common lip is spacelike for the same physical
metric. A strict difference of the original axis slopes fixes the
nonproportionality; no abstract causal cone substitutes for g. -/
theorem horizon_corner_original_immersed_lip_is_spacelike
    (g : MetricField M) (hLor : LorentzSignature g) (p : M)
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (z : SpaceTimeModel)
    (axis : SpaceModel) (P Q : SpaceModel → ℝ) (X : Y → SpaceModel) (u : Y → ℝ) (y : Y)
    (hX : DifferentiableAt ℝ X y) (hu : DifferentiableAt ℝ u y)
    (hP : DifferentiableAt ℝ P (X y)) (hQ : DifferentiableAt ℝ Q (X y))
    (hEqP : u =ᶠ[𝓝 y] (P ∘ X)) (hEqQ : u =ᶠ[𝓝 y] (Q ∘ X))
    (he : z+L (u y,X y) ∈ (extChartAt STModel p).target)
    (hGap : fderiv ℝ Q (X y) axis < fderiv ℝ P (X y) axis)
    (hNu : let G := coordTensor g p
      let q := originalCornerAmbientConormal L (fderiv ℝ P (X y))
      chartB G (z+L (u y,X y)) (chartGradient G q (z+L (u y,X y))) (chartGradient G q (z+L (u y,X y))) = 0)
    (hNv : let G := coordTensor g p
      let q := originalCornerAmbientConormal L (fderiv ℝ Q (X y))
      chartB G (z+L (u y,X y)) (chartGradient G q (z+L (u y,X y))) (chartGradient G q (z+L (u y,X y))) = 0)
    (hI : Injective (fderiv ℝ (fun s => z+L (u s,X s)) y)) :
    ∀ w : Y, w ≠ 0 →
      let v := fderiv ℝ (fun s => z+L (u s,X s)) y w
      0 < chartB (coordTensor g p) (z+L (u y,X y)) v v := by
  intro w hw
  dsimp only
  let K := fderiv ℝ (fun s => z+L (u s,X s)) y
  let q₁ := originalCornerAmbientConormal L (fderiv ℝ P (X y))
  let q₂ := originalCornerAmbientConormal L (fderiv ℝ Q (X y))
  have hNZ : K w ≠ 0 := fun hh => hw (hI (hh.trans (map_zero K).symm))
  have hA := original_corner_ambient_conormal_reads_physical_columns L (fderiv ℝ P (X y)) axis
  have hB := original_corner_ambient_conormal_reads_physical_columns L (fderiv ℝ Q (X y)) axis
  have hDiff : q₁ (L (0,axis)) < q₂ (L (0,axis)) := by
    change originalCornerAmbientConormal L (fderiv ℝ P (X y)) (L (0,axis)) <
      originalCornerAmbientConormal L (fderiv ℝ Q (X y)) (L (0,axis))
    rw [hA.2,hB.2]
    exact neg_lt_neg hGap
  obtain ⟨hK₁,hK₂⟩ := horizon_corner_original_lip_tangent_in_both_exact_kernels L z P Q X u y
    hX hu hP hQ hEqP hEqQ w
  exact horizon_corner_original_metric_joint_null_kernel_positive g hLor p (z+L (u y,X y)) he
    (L (1,0)) (L (0,axis)) q₁ q₂ hA.1 hB.1 hDiff hNu hNv (K w) hNZ hK₁ hK₂

end
end EMClassification
#print axioms EMClassification.horizon_corner_original_immersed_lip_is_spacelike
