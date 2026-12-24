import TOD6_HORIZON_ACTUAL_CORNER_COMMON_PHYSICAL_KERNEL_TANGENT

open Function
namespace EMClassification
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem original_corner_written_lip_chain_reads_actual_tangent
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (T : (Y × ℝ) ≃L[ℝ] SpaceModel) (z : SpaceTimeModel)
    (a t : Y → ℝ) (y u : Y) (ha : DifferentiableAt ℝ a y) (ht : DifferentiableAt ℝ t y) :
    fderiv ℝ (fun v => z+L (t v,T (v,a v))) y u =
      L (fderiv ℝ t y u,T (u,fderiv ℝ a y u)) := by
  have haT := T.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk ha.hasFDerivAt)
  have hh := ((L.hasFDerivAt.comp y (ht.hasFDerivAt.prodMk haT)).const_add z).fderiv
  exact congrArg (fun f : Y →L[ℝ] SpaceTimeModel => f u) hh

theorem original_corner_ambient_kernel_common_actual_fderiv_range
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (T : (Y × ℝ) ≃L[ℝ] SpaceModel) (z : SpaceTimeModel)
    (a t : Y → ℝ) (y : Y) (ha : DifferentiableAt ℝ a y) (ht : DifferentiableAt ℝ t y)
    (P Q : SpaceModel →L[ℝ] ℝ)
    (hP : ∀ u, P (T (u,fderiv ℝ a y u)) = fderiv ℝ t y u)
    (hQ : ∀ u, Q (T (u,fderiv ℝ a y u)) = fderiv ℝ t y u)
    (hGap : P (T (0,1)) ≠ Q (T (0,1)))
    (w : SpaceTimeModel)
    (hW₁ : originalCornerAmbientConormal L P w = 0)
    (hW₂ : originalCornerAmbientConormal L Q w = 0) :
    ∃ u : Y, fderiv ℝ (fun v => z+L (t v,T (v,a v))) y u = w := by
  obtain ⟨u,hu⟩ := original_corner_common_physical_kernel_is_lip_tangent L T P Q
    (fderiv ℝ a y) (fderiv ℝ t y) hP hQ hGap w hW₁ hW₂
  exact ⟨u,(original_corner_written_lip_chain_reads_actual_tangent L T z a t y u ha ht).trans hu⟩

end
end EMClassification
#print axioms EMClassification.original_corner_written_lip_chain_reads_actual_tangent
#print axioms EMClassification.original_corner_ambient_kernel_common_actual_fderiv_range
