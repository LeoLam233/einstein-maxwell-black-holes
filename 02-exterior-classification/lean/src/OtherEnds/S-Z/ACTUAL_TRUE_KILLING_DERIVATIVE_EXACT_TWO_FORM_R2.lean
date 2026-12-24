import TOD2_ANY_END_KID_06_R3
import TOD6_OTHER_END_ACTUAL_LIP_TWO_CONORMAL_DERIVATIVES_EIGENLINES

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1100000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Read the same physical Killing two-form through the actual written
connection acting on arbitrary tangent directions. The source is the
original H stationary generator, not a fitted field. -/
theorem OriginalKIDEndContext.other_end_actual_real_Killing_derivative_reads_same_two_form
    (Q : OriginalKIDEndContext (M:=M) (S:=S))
    (p : M) (z : SpaceTimeModel) (hz : z ∈ (extChartAt STModel p).target) :
    let G := coordTensor Q.raw.g p
    let W := writtenGenerator Q.raw.flow p
    let A := anyEnd_normChartNablaAsLinear G W z
    let F : ActualCovector M := fun y => Q.raw.g y (Q.raw.T y)
    DifferentiableAt ℝ W z ∧
    (∀ u v, chartB G z (A u) v = -chartB G z u (A v)) ∧
    ∀ u v, chartB (coordTensor (actualExteriorOne F) p) z u v = 2*chartB G z (A u) v := by
  intro G W A F
  let V := normWrittenFlowV (Q.raw.normWrittenOriginalFlow p)
  have hE : W =ᶠ[𝓝 z] V := Q.norm_original_written_generators_eq_germ p z hz
  have hReg := Q.raw.norm_original_true_written_killing p hz
  have hW : DifferentiableAt ℝ W z :=
    (hReg.1.differentiableAt (by decide)).congr_of_eventuallyEq hE
  have hRead (u : SpaceTimeModel) : A u = normChartNabla G V z u := by
    change anyEnd_normChartNablaAsLinear G W z u = _
    rw [anyEnd_norm_chartNabla_asLinear_apply]
    unfold normChartNabla
    rw [hE.fderiv_eq,hE.self_of_nhds]
  refine ⟨hW,?_,?_⟩
  · intro u v
    rw [hRead,hRead]
    exact eq_neg_of_add_eq_zero_left (hReg.2.self_of_nhds u v)
  · intro u v
    rw [hRead]
    exact Q.norm_original_written_exterior_reads_two_KID p z u v hz

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_real_Killing_derivative_reads_same_two_form