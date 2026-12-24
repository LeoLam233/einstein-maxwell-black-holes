import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_NORMAL_IMMERSION_GAMMA_CANCELLATION_R2

/-! The actual second fundamental form of the tilted graph
recharts by the true two tangent slots. The ordinary
acceleration correction is tangent and hence pairs to
zero with the same future unit normal. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff
noncomputable section

theorem actualGraph_true_same_second_fundamental_form_under_rechart
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (F : SpaceModel→SpaceModel)
    (x a b : SpaceModel)
    (jC : ContDiffAt ℝ (1+1) j (F x)) (FC : ContDiffAt ℝ (1+1) F x)
    (near : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ F y ∧ DifferentiableAt ℝ j (F y))
    (ortho : ∀ u,chartB G (j (F x)) (n (F x)) (fderiv ℝ j (F x) u)=0) :
    -chartB G ((j∘F) x) ((n∘F) x) (immersionSecond G (j∘F) x a b)=
      -chartB G (j (F x)) (n (F x)) (immersionSecond G j (F x) (fderiv ℝ F x a) (fderiv ℝ F x b)) := by
  change -chartB G (j (F x)) (n (F x)) (immersionSecond G (j∘F) x a b)=_
  rw [actualGraph_immersion_second_under_same_true_spatial_rechart G j F x a b jC FC near,
    map_add,ortho,add_zero]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_true_same_second_fundamental_form_under_rechart
