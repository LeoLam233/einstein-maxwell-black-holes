import TOD2_CORNER_GNC_ACTUAL_CLOSED_SIDE_METRIC_EXACT_R2

/-! A genuine overlap of the two original positive immersions
transports every same physical tensor, not only the zero section.
The resulting metric identity has an exact continuous closure. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem gnc_actual_same_original_written_point_map_transports_metric_and_Faraday
    (G H F:Cov2) (old new ϕ:E→E) (x:E)
    (D:DifferentiableAt ℝ ϕ x) (DO:DifferentiableAt ℝ old (ϕ x))
    (DA:(old∘ϕ)=ᶠ[𝓝 x]new)
    (OG:∀u v,immersionMetric F old (ϕ x) u v=chartB G (ϕ x) u v)
    (NG:∀u v,immersionMetric F new x u v=chartB H x u v) :
    ∀u v,immersionMetric G ϕ x u v=chartB H x u v := by
  have PX : old (ϕ x)=new x:=DA.self_of_nhds
  have P := ((DO.hasFDerivAt.comp x D.hasFDerivAt).congr_of_eventuallyEq DA.symm).fderiv
  intro u v
  unfold immersionMetric
  rw [←OG]
  unfold immersionMetric
  have R (w:E) : fderiv ℝ old (ϕ x) (fderiv ℝ ϕ x w)=fderiv ℝ new x w :=
    congrArg (fun L:E→L[ℝ]E=>L w) P.symm
  rw [PX,R,R]
  exact NG u v

theorem gnc_actual_completed_written_overlap_holds_on_same_closed_quadrant
    {G H F:Cov2} {old new ϕ:E→E} {U Q:Set E} {x:E}
    (xQ:x∈closure Q) (hopen:IsOpen Q)
    (D:∀y∈Q,DifferentiableAt ℝ ϕ y) (DO:∀y∈Q,DifferentiableAt ℝ old (ϕ y))
    (DA:EqOn (old∘ϕ) new Q)
    (OG:∀y∈Q,∀u v,immersionMetric F old (ϕ y) u v=chartB G (ϕ y) u v)
    (NG:∀y∈Q,∀u v,immersionMetric F new y u v=chartB H y u v)
    (Hx:MetricConnectionAt H x) (Gx:MetricConnectionAt G (ϕ x))
    (S:ContDiffAt ℝ (1+1) ϕ x) (_xU:x∈U) :
    ∀u v,immersionMetric G ϕ x u v=chartB H x u v := by
  apply gnc_actual_closed_side_reads_same_open_metric_pair H G ϕ Q x xQ S Hx Gx
  intro y yQ
  exact gnc_actual_same_original_written_point_map_transports_metric_and_Faraday G H F old new ϕ y
    (D y yQ) (DO y yQ) ((hopen.eventually_mem yQ).mono DA) (OG y yQ) (NG y yQ)

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_same_original_written_point_map_transports_metric_and_Faraday
#print axioms EMClassification.WedgeEdge.gnc_actual_completed_written_overlap_holds_on_same_closed_quadrant
