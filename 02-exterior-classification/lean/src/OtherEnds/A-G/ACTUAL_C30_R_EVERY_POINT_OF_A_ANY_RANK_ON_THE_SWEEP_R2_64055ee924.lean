import DOC_STATIONARY_CLOCK_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem the_inverse_derivatives_of_two_genuine_smooth_inverse_chart_germs_work_at_every_nearby_point_in_one_and_the_same_source_neighborhood
    {E D:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
    (F:E→D)(B:D→E)(x:E)(fs:ContDiffAt ℝ (1+1) F x)(bs:ContDiffAt ℝ (1+1) B (F x))
    (left:B ∘ F=ᶠ[𝓝 x]id)(right:F ∘ B=ᶠ[𝓝 (F x)]id):
    ∀ᶠ y in 𝓝 x,Bijective (fderiv ℝ F y) ∧
      LeftInverse (fderiv ℝ B (F y)) (fderiv ℝ F y) ∧ RightInverse (fderiv ℝ B (F y)) (fderiv ℝ F y):=by
  filter_upwards [fs.eventually (by decide),fs.continuousAt.eventually (bs.eventually (by decide)),
    left.eventuallyEq_nhds,fs.continuousAt.eventually right.eventuallyEq_nhds] with y f b l r
  have h:B (F y)=y:=l.self_of_nhds
  have eg:(fderiv ℝ B (F y)).comp (fderiv ℝ F y)=ContinuousLinearMap.id ℝ E:=by
    rw [←fderiv_comp y (b.differentiableAt (by decide)) (f.differentiableAt (by decide)),l.fderiv_eq];exact fderiv_id
  have ef:(fderiv ℝ F y).comp (fderiv ℝ B (F y))=ContinuousLinearMap.id ℝ D:=by
    have fy:DifferentiableAt ℝ F (B (F y)):=by rw [h];exact f.differentiableAt (by decide)
    have eq:=fderiv_comp (F y) fy (b.differentiableAt (by decide))
    rw [r.fderiv_eq,fderiv_id,h] at eq
    exact eq.symm
  have il:LeftInverse (fderiv ℝ B (F y)) (fderiv ℝ F y):=fun v=>DFunLike.congr_fun eg v
  have ir:RightInverse (fderiv ℝ B (F y)) (fderiv ℝ F y):=fun v=>DFunLike.congr_fun ef v
  exact ⟨⟨il.injective,ir.surjective⟩,il,ir⟩
end
end EMClassification
#print axioms EMClassification.the_inverse_derivatives_of_two_genuine_smooth_inverse_chart_germs_work_at_every_nearby_point_in_one_and_the_same_source_neighborhood
