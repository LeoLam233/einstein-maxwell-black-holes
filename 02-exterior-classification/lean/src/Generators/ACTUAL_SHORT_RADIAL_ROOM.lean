import TOD6_HORIZON_GENERATOR_ACTUAL_REAL_NORMAL_RADIAL_ARC_R2

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The physical normal is retained at its actual size. Choosing a
short radial room follows from openness of the genuine launch domain
at the zero tangent on its own center. -/
theorem ClassificationInput.original_short_radial_room_from_zero_launch
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (x N : SpaceTimeModel) (h0 : (x,0) ∈ A.domain) :
    ∃ ε > (0:ℝ), ∀ r ∈ Icc (-ε) ε, (x,r • N) ∈ A.domain := by
  let f := fun r : ℝ => (x,r • N)
  have hf : Continuous f := continuous_const.prodMk (continuous_id.smul continuous_const)
  have hf0 : f 0 = (x,0) := by simp only [f,zero_smul]
  have hF : ∀ᶠ r in 𝓝 (0:ℝ), f r ∈ A.domain :=
    hf.continuousAt.eventually (A.domain_open.eventually_mem (hf0.symm ▸ h0))
  obtain ⟨d,hd,hB⟩ := Metric.mem_nhds_iff.mp hF
  refine ⟨d/2,half_pos hd,fun r hr => hB ?_⟩
  rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
  exact ⟨(by linarith : -d < -(d/2)).trans_le hr.1,hr.2.trans_lt (half_lt_self hd)⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_short_radial_room_from_zero_launch