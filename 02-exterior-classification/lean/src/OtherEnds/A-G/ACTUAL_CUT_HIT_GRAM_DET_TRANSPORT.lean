import TOD6_OTHER_END_ACTUAL_CUT_HIT_CARTESIAN_GRAM
import TOD6_OTHER_END_PROJECTED_GRAM_PRICE_R2
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The determinant of the two Cartesian derivative columns uses the
physical induced metric, equal to the same original null-label Gram. -/
theorem other_end_actual_cut_hit_gram_determinant_transport
    (P : ℝ × E → V) (τ : E → ℝ) (J : X → V) (z : E) (Xcoord : E → X)
    (hP : DifferentiableAt ℝ P (τ z,z)) (hτ : DifferentiableAt ℝ τ z)
    (hJ : DifferentiableAt ℝ J (Xcoord z)) (hX : DifferentiableAt ℝ Xcoord z)
    (hWrite : (fun y => P (τ y,y)) =ᶠ[𝓝 z] J ∘ Xcoord)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hSym : ∀ a b, B a b = B b a)
    (h : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (hMetric : ∀ u v, h u v = B (fderiv ℝ J (Xcoord z) u) (fderiv ℝ J (Xcoord z) v))
    (k : V) (hK : fderiv ℝ P (τ z,z) (1,0) = k) (hN : B k k = 0)
    (u v : E) (hu : B k (fderiv ℝ P (τ z,z) (0,u)) = 0)
    (hv : B k (fderiv ℝ P (τ z,z) (0,v)) = 0) :
    otherEndGram2 h (fderiv ℝ Xcoord z u) (fderiv ℝ Xcoord z v) =
      otherEndGram2 B (fderiv ℝ P (τ z,z) (0,u)) (fderiv ℝ P (τ z,z) (0,v)) := by
  unfold otherEndGram2
  simp only [hMetric]
  rw [other_end_actual_cut_hit_has_same_Cartesian_gram P τ J z Xcoord
      hP hτ hJ hX hWrite B hSym k hK hN u u hu hu,
    other_end_actual_cut_hit_has_same_Cartesian_gram P τ J z Xcoord
      hP hτ hJ hX hWrite B hSym k hK hN v v hv hv,
    other_end_actual_cut_hit_has_same_Cartesian_gram P τ J z Xcoord
      hP hτ hJ hX hWrite B hSym k hK hN u v hu hv]

end
end EMClassification
#print axioms EMClassification.other_end_actual_cut_hit_gram_determinant_transport

