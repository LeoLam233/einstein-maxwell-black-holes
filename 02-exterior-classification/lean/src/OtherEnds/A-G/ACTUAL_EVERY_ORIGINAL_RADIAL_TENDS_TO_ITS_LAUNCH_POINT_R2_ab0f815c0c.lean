import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_EDGE_PAST_RAY_FORBIDDEN_R2
import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_LAMBDA_LABEL_PROJECTS_TO_THE_TRUE_OLD_CUT_CLOSURE_AND_THE_REAL_DOC_FRONTIER_R2
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


theorem ClassificationInput.other_end_actual_canonical_exponential_along_every_physical_vector_tends_to_its_true_base
    (H : ClassificationInput (M:=M) (S:=S)) (p:M) (N:TVec p) :
    Tendsto (fun r:ℝ => H.actualExpBase (p,r • N)) (𝓝 0) (𝓝 p) := by
  let e := extChartAt STModel p
  let z := e p
  let W := chartForward p p N
  let a := fun r:ℝ => (z,r • W)
  have he : p∈e.source := mem_extChartAt_source p
  have hz : z∈e.target := e.map_source he
  obtain ⟨A⟩ := actualChartIVP_exists H.g H.g_smooth H.lorentz p e.target
    (isOpen_extChartAt_target p) (Subset.refl _) z hz
  have hG := actualWritten_regularSpray H.g H.g_smooth H.lorentz p (Subset.refl e.target)
  have ha : Continuous a := continuous_const.prodMk (continuous_id.smul continuous_const)
  have h0 : a 0=(z,0) := by simp only [a,zero_smul]
  have hDom : a 0∈A.domain := h0.symm ▸ A.domain_mem
  have hZa : A.exp (a 0) = z := by rw [h0,A.exp_zero hG A.domain_mem]
  have hE0 : ContinuousAt A.exp (a 0) := (A.joint_regular hDom).snd.continuousAt
  have hPos := hE0.comp (ha.continuousAt (x:=0))
  have hTar : A.exp (a 0)∈e.target := by rw [hZa]; exact hz
  have hInv : ContinuousAt e.symm (A.exp (a 0)) :=
    (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds hTar)
  have hWrite : ∀ r : ℝ, phaseOut p (a r) = (p,r • N) := by
    intro r
    apply Prod.ext (e.left_inv he)
    change mfderiv STModel STModel e.symm z (r • W)=r • N
    have h' : mfderiv STModel STModel e.symm z (r • W)=r • mfderiv STModel STModel e.symm z W :=
      (mfderiv STModel STModel e.symm z).map_smul r W
    exact h'.trans (congrArg (fun v : SpaceTimeModel => r • v) (chartBackward_forward p p he N))
  have hEq : (fun t : ℝ => e.symm (A.exp (a t))) =ᶠ[𝓝 0] (fun r => H.actualExpBase (p,r • N)) := by
    filter_upwards [ha.continuousAt.preimage_mem_nhds (A.domain_open.mem_nhds hDom)] with r hr
    exact (H.actualExpBase_eq_written_launch p A (Subset.refl _) hr).symm.trans (congrArg H.actualExpBase (hWrite r))
  have hT := (hInv.comp (f:=fun r:ℝ => A.exp (a r)) hPos).tendsto
  change Tendsto (fun r => e.symm (A.exp (a r))) (𝓝 0) (𝓝 (e.symm (A.exp (a 0)))) at hT
  rw [hZa,e.left_inv he] at hT
  exact (tendsto_congr' hEq).mp hT

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_canonical_exponential_along_every_physical_vector_tends_to_its_true_base
