import TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_COVECTOR_NULL_FROM_KERNEL_R2
import TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_CONORMAL_ZERO_EXACT_TANGENT
import TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_CONORMAL_CONTINUOUS_AFFINE

open Set Filter Function
namespace EMClassification
noncomputable section

/-- Transport the genuine old null normal through an isometric chart
change. Only inclusion of the new graph tangents in the old tangent
space is needed; surjectivity is for the ambient chart differential. -/
theorem horizon_corner_physical_null_from_same_rewritten_graph
    (G G₀ : Cov2) (z z₀ : SpaceTimeModel)
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (b : SpaceModel → ℝ) (x : SpaceModel) (hb : DifferentiableAt ℝ b x)
    (A : SpaceTimeModel →L[ℝ] SpaceTimeModel) (hA : Surjective A)
    (hIso : ∀ u v, chartB G z u v = chartB G₀ z₀ (A u) (A v))
    (hDet : IsUnit (G z).det) (hSym : ∀ a b, chartB G z a b = chartB G z b a)
    (k₀ : SpaceTimeModel) (hk₀ : k₀ ≠ 0)
    (hN₀ : chartB G₀ z₀ k₀ k₀ = 0)
    (hPerp₀ : ∀ u : SpaceModel,
      chartB G₀ z₀ (A (fderiv ℝ (normWedgeGraph L b) x u)) k₀ = 0) :
    let q := normWedgeConormal L b x
    chartB G z (chartGradient G q z) (chartGradient G q z) = 0 := by
  dsimp only
  let q := originalCornerAmbientConormal L (fderiv ℝ b x)
  obtain ⟨k,hk⟩ := hA k₀
  have hn : k ≠ 0 := by
    intro h
    exact hk₀ (by rw [←hk,h,map_zero])
  have hOne : q (L (1,0)) = 1 := (original_corner_ambient_conormal_reads_physical_columns L _ 0).1
  have hPerp : ∀ u, q u = 0 → chartB G z u k = 0 := by
    intro u hu
    rw [hIso,hk,←horizon_corner_physical_conormal_zero_reads_exact_tangent L b x u hb hu]
    exact hPerp₀ _
  have hnd := horizon_corner_original_metric_right_nondegenerate G z
  have hK : q k = 0 := by
    let c := chartB G z (L (1,0)) k
    have hRead (v : SpaceTimeModel) : chartB G z v k = q v*c := by
      have hZero : q (v-q v • L (1,0)) = 0 := by rw [map_sub,map_smul,smul_eq_mul,hOne,mul_one,sub_self]
      have hV := hPerp _ hZero
      rw [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul] at hV
      linarith only [hV]
    have hc : c ≠ 0 := by
      intro hc
      exact hn (hnd k hDet hSym (fun v => by rw [hRead,hc,mul_zero]))
    have hNull : chartB G z k k = 0 := by rw [hIso,hk,hN₀]
    have hz := (hRead k).symm.trans hNull
    exact (mul_eq_zero.mp hz).resolve_right hc
  exact horizon_corner_physical_covector_null_of_metric_tangent G z (L (1,0)) k hDet q hOne hn hK hPerp
    (fun u => hnd u hDet hSym)

end
end EMClassification
#print axioms EMClassification.horizon_corner_physical_null_from_same_rewritten_graph
