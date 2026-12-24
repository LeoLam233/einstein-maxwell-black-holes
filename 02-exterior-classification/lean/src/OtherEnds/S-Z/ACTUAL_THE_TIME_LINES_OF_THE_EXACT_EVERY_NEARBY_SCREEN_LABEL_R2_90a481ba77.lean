import TOD6_OTHER_END_ACTUAL_REPLACING_ONLY_THE_TRANSVERSE_FLOW_LABEL_BY_THE_ACTUAL_SHEET_HEIGHT_PRESERVES_THE_FULL_NATIVE_JACOBIAN_AND_MAKES_THE_GENUINE_SHEET_THE_EXACT_ZERO_SECTION_R2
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

theorem the_actual_inverse_of_an_adapted_true_horizon_chart_integrates_the_genuine_metric_normal_on_every_nearby_zero_section_time_line
    (W:SpaceTimeModel→OriginalGeneratorTubeParameters) (U:OriginalGeneratorTubeParameters→SpaceTimeModel)
    (Z:SpaceTimeModel→SpaceTimeModel) (f:SpaceTimeModel→ℝ) (u0:U 0=0)
    (wc:ContDiffAt ℝ (1+1) W 0) (uc:ContDiffAt ℝ (1+1) U 0)
    (left:∀ᶠ y:SpaceTimeModel in 𝓝 0,U (W y)=y)
    (right:∀ᶠ q:OriginalGeneratorTubeParameters in 𝓝 0,W (U q)=q ∧ f (U q)=q.2.2)
    (speed:∀ᶠ y:SpaceTimeModel in 𝓝 0,f y=0→fderiv ℝ W y (Z y)=(1,(0,0))):
    ∀ᶠ q:OriginalGeneratorTubeParameters in 𝓝 0, q.2.2=0 →
      HasDerivAt (fun t:ℝ=>U (t,q.2)) (Z (U q)) q.1:=by
  obtain ⟨r,hr,region⟩:=Metric.nhds_basis_ball.mem_iff.mp left
  have un:Tendsto U (𝓝 0) (𝓝 0):=u0 ▸ uc.continuousAt.tendsto
  have wn:∀ᶠ y:SpaceTimeModel in 𝓝 0,ContDiffAt ℝ (1+1) W y:=wc.eventually (by decide)
  have ur:∀ᶠ q:OriginalGeneratorTubeParameters in 𝓝 0,ContDiffAt ℝ (1+1) U q:=uc.eventually (by decide)
  filter_upwards [right,un.eventually wn,ur,un.eventually speed,un.eventually (ball_mem_nhds (0:SpaceTimeModel) hr)] with q read wj uj js ball
  intro zero
  let y:=U q
  have chart:W y=q:=read.1
  have du:HasFDerivAt U (fderiv ℝ U q) (W y):=chart.symm ▸ (uj.differentiableAt (by decide)).hasFDerivAt
  have dw:HasFDerivAt W (fderiv ℝ W y) y:=(wj.differentiableAt (by decide)).hasFDerivAt
  have locInv:∀ᶠ v:SpaceTimeModel in 𝓝 y,U (W v)=v:=Filter.mem_of_superset (isOpen_ball.mem_nhds ball) region
  have idj:HasFDerivAt (fun v:SpaceTimeModel=>v) ((fderiv ℝ U q).comp (fderiv ℝ W y)) y:=
    (du.comp y dw).congr_of_eventuallyEq (locInv.mono fun _ h=>h.symm)
  have eq:=idj.unique (hasFDerivAt_id y)
  have app:=DFunLike.congr_fun eq (Z y)
  change fderiv ℝ U q (fderiv ℝ W y (Z y))=Z y at app
  rw [js (read.2.trans zero)] at app
  have line:HasDerivAt (fun t:ℝ=>(t,q.2)) (1,(0,0)) q.1:=(hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  exact app ▸ (uj.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt q.1 line
end
end EMClassification
#print axioms EMClassification.the_actual_inverse_of_an_adapted_true_horizon_chart_integrates_the_genuine_metric_normal_on_every_nearby_zero_section_time_line
