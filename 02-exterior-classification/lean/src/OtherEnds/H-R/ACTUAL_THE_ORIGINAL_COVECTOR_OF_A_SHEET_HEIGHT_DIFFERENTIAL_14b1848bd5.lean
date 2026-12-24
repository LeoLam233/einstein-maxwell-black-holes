import TOD6_OTHER_END_ACTUAL_THE_VELOCITY_OF_ANY_REAL_DOC_FRONTIER_CURVE_IS_IN_THE_KERNEL_OF_THE_TRUE_ORDINARY_SHEET_HEIGHT
import TOD6_HORIZON_GENERATOR_ACTUAL_SAME_ORDINARY_STATIONARY_BARRIER_R2
import TOD6_HORIZON_NULL_RADICAL_R3
import TOD6_OTHER_END_ACTUAL_TWO_REAL_TANGENT_COVECTORS_WITH_THE_SAME_NULL_HYPERPLANE_DIFFER_BY_A_NONZERO_SCALAR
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


/-- A physical null generator orbit (through p and in the true
frontier) and g(k,N) nonzero produce the true smooth graph together
with nonvanishing height derivative for N, without a geometric chart
or independent crossing assumption in the input. -/
theorem ClassificationInput.other_end_actual_original_null_orbit_covector_is_proportional_to_the_original_smooth_sheet_differential
    (H : ClassificationInput (M:=M) (S:=S)) (p:M)
    (hp:p∈H.HplusClosed) (hvis:p∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (k N:TVec p) (hk:H.g p k k=0) (hCross:H.g p k N≠0)
    (γ:ℝ→M) (h0:γ 0=p) (hc:ContinuousAt γ 0)
    (hFr:∀ᶠ s in 𝓝 (0:ℝ), γ s∈frontier H.outside)
    (hVel:HasDerivAt (fun s => (extChartAt STModel p) (γ s)) (chartForward p p k) 0) :
    ∃ V:Set M, ∃ D:H.ActualHorizonGraphBox p V,
      ContDiffAt ℝ 1 (horizonActualGraphDefining D.b) 0 ∧
      ∃ c:ℝ, c≠0 ∧ ∀ w:TVec p, H.g p k w=c*fderiv ℝ (horizonActualGraphDefining D.b) 0 (D.L.symm (chartForward p p w)) := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨V,_,_,D,r,hr,hb,hR⟩ := H.original_future_horizon_smooth_physical_rigidity hp hvis
  let e := extChartAt STModel p
  let z := e p
  let G := nullFluxBoxMetric (coordTensor H.g p) z D.L
  let f := horizonActualGraphDefining D.b
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun y:SpaceModel => J (D.b y,y)
  let m := chartGradient G f 0
  let Q := chartB G 0
  let u := fun v:TVec p => D.L.symm (chartForward p p v)
  have hx0 : X 0=0 := by change J (D.b 0,0)=_; rw [D.center]; exact J.map_zero
  have hm : Q m m=0 := by
    have h := (hR 0 (mem_ball_self hr)).1
    change chartB G (X 0) (chartGradient G f (X 0)) (chartGradient G f (X 0))=0 at h
    rwa [hx0] at h
  have hB0 : ContDiffAt ℝ 1 D.b 0 := (hb.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).of_le (by simp)
  have hπ : nullAreaGraphProjection (0:SpaceTimeModel)=0 := map_zero _
  have hf0 : ContDiffAt ℝ 1 f 0 := by
    have hB' : ContDiffAt ℝ 1 D.b (nullAreaGraphProjection (0:SpaceTimeModel)) := hπ.symm ▸ hB0
    exact (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin 4 => ℝ) 0).contDiff.contDiffAt.sub (hB'.comp 0 nullAreaGraphProjection.contDiff.contDiffAt)
  have hDiff : DifferentiableAt ℝ f 0 := hf0.differentiableAt (by decide)
  have hVert := horizon_graph_gradient_defining_vertical_unit D.b 0 (hB0.differentiableAt (by decide))
  change fderiv ℝ f (X 0) (eAxis 0)=1 at hVert
  rw [hx0] at hVert
  have hz := D.written_box 0 (mem_closedBall_self D.radius_pos.le)
  have hMetric := (H.actual_horizon_affine_connection_and_jet p z D.L hz).1
  have hUnit : IsUnit (G 0).det := isUnit_iff_ne_zero.mpr
    (nullArea_affineMetric_det_negative _ _ _ _ (actualWritten_lorentz_det_negative H.g H.lorentz p hz)).ne
  have hGrad (w:SpaceTimeModel) : Q m w = fderiv ℝ f 0 w :=
    (hMetric.symm _ _).trans (chartGradient_pair G f 0 w hUnit)
  obtain ⟨E,hE⟩ := horizon_actual_affine_written_Lorentz_frame H.g H.lorentz p z 0 D.L hz
  obtain ⟨U,W,hS⟩ := horizon_lightScreen_from_written_Lorentz_frame Q E hE m
  have hT := H.other_end_actual_vector_of_an_original_frontier_orbit_is_tangent_in_each_differentiable_ordinary_room
    p k γ h0 hc hFr hVel D hDiff
  have hRead (v w:TVec p) : Q (u v) (u w)=H.g p v w := by
    dsimp only [Q,G,u]
    rw [nullFluxBoxMetric_bilinear,map_zero,add_zero,D.L.apply_symm_apply,D.L.apply_symm_apply]
    rw [chartB_read_at_source _ p p (mem_extChartAt_source p),chartBackward_forward p p (mem_extChartAt_source p) v,
      chartBackward_forward p p (mem_extChartAt_source p) w]
  have hRad := horizon_null_radical_of_zero_square Q m U W (u k) hS hMetric.symm hm (t:=eAxis 0)
    (by rw [hGrad,hVert]; exact one_ne_zero) ((hGrad (u k)).trans hT) ((hRead k k).trans hk)
  have hCN : Q (u k) (u N)≠0 := by rw [hRead]; exact hCross
  obtain ⟨hne,hEq⟩ := other_end_actual_nonzero_covector_annihilating_a_unit_defining_kernel_is_a_nonzero_scalar_multiple
    (fderiv ℝ f 0) (Q (u k)) (eAxis 0) (u N) hVert hCN (fun w hw => hRad w ((hGrad w).trans hw))
  refine ⟨V,D,hf0,Q (u k) (eAxis 0),hne,?_⟩
  intro w
  exact (hRead k w).symm.trans (hEq (u w))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_null_orbit_covector_is_proportional_to_the_original_smooth_sheet_differential
