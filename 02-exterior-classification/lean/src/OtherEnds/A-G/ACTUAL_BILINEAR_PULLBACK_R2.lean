import TOD6_OTHER_END_ACTUAL_CUT_HIT_GRAM_DET_TRANSPORT
open Set
namespace EMClassification
noncomputable section
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Use the original physical bilinear form, composed with both slots of
the SAME marked cut derivative. -/
def otherEndWrittenBilinearPullback
    (B : V →L[ℝ] V →L[ℝ] ℝ) (A : X →L[ℝ] V) : X →ₗ[ℝ] X →ₗ[ℝ] ℝ where
  toFun u := ((B (A u)).comp A).toLinearMap
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro w
    change B (A (u+v)) (A w) = B (A u) (A w) + B (A v) (A w)
    rw [map_add,map_add,add_apply]
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro w
    change B (A (c • u)) (A w) = c * B (A u) (A w)
    rw [map_smul,map_smul,smul_apply,smul_eq_mul]

@[simp] theorem other_end_written_bilinear_pullback_read
    (B : V →L[ℝ] V →L[ℝ] ℝ) (A : X →L[ℝ] V) (u v : X) :
    otherEndWrittenBilinearPullback B A u v = B (A u) (A v) := rfl

end
end EMClassification
#print axioms EMClassification.other_end_written_bilinear_pullback_read

