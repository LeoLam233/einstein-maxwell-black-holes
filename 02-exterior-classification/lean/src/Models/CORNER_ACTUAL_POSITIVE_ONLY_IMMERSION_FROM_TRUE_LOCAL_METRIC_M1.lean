import TOD2_CORNER_GNC_ACTUAL_CLOSED_OVERLAP_PRODUCES_OWN_ONTO_R2

/-! In an artificial quadrant the map to the original spacetime
need only exist on the positive interior. Each point may use a
different physical chart. No smooth physical map, or even a physical
point, is required on the added corner. The actual pullback metric
itself supplies full rank. -/
namespace EMClassification.WedgeEdge
open Set Filter Function Topology
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 970000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem gnc_actual_positive_only_physical_projection_is_locally_injective
    (H:ClassificationInput (M:=M) (S:=S)) (P:Set E) (i:P→M) (G:Cov2)
    (gen:∀z:P,∃p:M,∃k:E→E, ContDiffAt ℝ ∞ k z.val ∧
      (∀ᶠ t in 𝓝 z, i t=(extChartAt STModel p).symm (k t.val) ∧ k t.val∈(extChartAt STModel p).target) ∧
      (G z.val).det ≠ 0 ∧
      ∀v w:E,immersionMetric (coordTensor H.g p) k z.val v w=chartB G z.val v w) (z:P) :
    ∃U∈𝓝 z,InjOn i U := by
  obtain ⟨p,k,smooth,actual,det,met⟩:=gen z
  let D:=fderiv ℝ k z.val
  have inj:Injective D.toLinearMap:=by
    intro v w eq
    apply gnc_actual_nondegenerate_written_metric_detects_same_right_vector G z.val det
    intro u
    rw [←met u v,←met u w]
    change chartB (coordTensor H.g p) (k z.val) (D u) (D v)=chartB (coordTensor H.g p) (k z.val) (D u) (D w)
    exact congrArg (fun t:E=>chartB (coordTensor H.g p) (k z.val) (D u) t) (show D v=D w from eq)
  have sur:Surjective D.toLinearMap:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=D.toLinearMap) rfl).mp inj
  let e:E≃L[ℝ]E:=(LinearEquiv.ofBijective D.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  have de:HasFDerivAt k e.toContinuousLinearMap z.val:=(smooth.differentiableAt (by simp)).hasFDerivAt
  let t:=smooth.toOpenPartialHomeomorph k de (by simp)
  have zt:z.val∈t.source:=smooth.mem_toOpenPartialHomeomorph_source de (by simp)
  let V:Set P:={s| i s=(extChartAt STModel p).symm (k s.val) ∧ k s.val∈(extChartAt STModel p).target}
  let U:=V∩((Subtype.val:P→E) ⁻¹' t.source)
  have n:U∈𝓝 z:=inter_mem actual ((t.open_source.preimage continuous_subtype_val).mem_nhds zt)
  refine ⟨U,n,?_⟩
  intro x X y Y xy
  apply Subtype.ext
  apply t.injOn X.2 Y.2
  apply (extChartAt STModel p).symm.injOn X.1.2 Y.1.2
  exact X.1.1.symm.trans (xy.trans Y.1.1)

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_positive_only_physical_projection_is_locally_injective
