import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_COVECTOR_OF_A_REAL_NULL_FRONTIER_ORBIT_EQUALS_A_NONZERO_MULTIPLE_OF_THE_ACTUAL_SMOOTH_SHEET_HEIGHT_DIFFERENTIAL
import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_PHYSICAL_TRANSVERSE_R2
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


theorem ClassificationInput.every_true_visible_ordinary_future_event_owns_a_native_null_screen_frame_normalized_on_the_exact_original_defining_height_and_stationary_field
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (hp:p∈H.HplusClosed)
    (hvis:p∈chronoFuture H.g H.timeDirection H.saturatedEnd):
    ∃ V:Set M,IsOpen V ∧ p∈V ∧ ∃ D:H.ActualHorizonGraphBox p V,
      D.OriginalSmoothPhysicalHorizon ∧ ContDiffAt ℝ 1 (horizonActualGraphDefining D.b) 0 ∧
      ∃ k X Y N:TVec p, k≠0 ∧ H.g p k k=0 ∧ LightScreen (H.g p) k X Y ∧
      H.g p k N=1 ∧ H.g p X N=0 ∧ H.g p Y N=0 ∧ H.g p N N=0 ∧
      H.g p k (H.T p)=0 ∧
      D.L.symm (chartForward p p k)=chartGradient (nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L) (horizonActualGraphDefining D.b) 0 ∧
      ∀ v:TVec p,H.g p k v=fderiv ℝ (horizonActualGraphDefining D.b) 0 (D.L.symm (chartForward p p v)):=by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨V,hOpen,hIn,D,r,hr,hb,hR⟩ := H.original_future_horizon_smooth_physical_rigidity hp hvis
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
  have hRead (v w:TVec p) : Q (u v) (u w)=H.g p v w := by
    dsimp only [Q,G,u]
    rw [nullFluxBoxMetric_bilinear,map_zero,add_zero,D.L.apply_symm_apply,D.L.apply_symm_apply]
    rw [chartB_read_at_source _ p p (mem_extChartAt_source p),chartBackward_forward p p (mem_extChartAt_source p) v,
      chartBackward_forward p p (mem_extChartAt_source p) w]

  let back:=fun v:SpaceTimeModel=>chartBackward p p (D.L v)
  have room:p∈e.source:=mem_extChartAt_source p
  have ub(v:SpaceTimeModel):u (back v)=v:=by
    change D.L.symm (chartForward p p (chartBackward p p (D.L v)))=v
    rw [chartForward_backward p p room,D.L.symm_apply_apply]
  have phys(v w:SpaceTimeModel):H.g p (back v) (back w)=Q v w:=by
    rw [←hRead,ub,ub]
  let k:=back m
  let E₁:=back U
  let E₂:=back W
  let n₀:=back (eAxis 0)
  have kn:H.g p k k=0:=(phys m m).trans hm
  have scr:LightScreen (H.g p) k E₁ E₂:=⟨(phys m U).trans hS.kX,(phys m W).trans hS.kY,
    (phys U U).trans hS.XX,(phys W W).trans hS.YY,(phys U W).trans hS.XY⟩
  have cross:H.g p k n₀=1:=(phys m (eAxis 0)).trans ((hGrad _).trans hVert)
  have nonzero:k≠0:=by
    intro h
    have zzero:H.g p k n₀=0:=by rw [h,map_zero,zero_apply]
    exact zero_ne_one (zzero.symm.trans cross)
  have gram:horizonScreenGramDet Q U W≠0:=by
    change Q U U * Q W W - (Q U W)^2 ≠ 0
    rw [hS.XX,hS.YY,hS.XY]
    norm_num
  have nv:Q m (eAxis 0)≠0:=fun h=>zero_ne_one (h.symm.trans ((hGrad _).trans hVert))
  let n:=horizonGeneratorNullNonorthogonal Q m U W (eAxis 0)
  obtain ⟨c1,c2,c3,c4⟩:=horizon_generator_null_nonorthogonal_slots Q m U W (eAxis 0)
    hMetric.symm hm hS.kX hS.kY nv gram
  have law(v:TVec p):H.g p k v=fderiv ℝ f 0 (u v):=by
    rw [←hRead]
    change Q (u (back m)) (u v)=_
    rw [ub]
    exact hGrad (u v)
  have st:H.g p k (H.T p)=0:=(law _).trans (D.actual_horizon_center_stationary_tangent hp hDiff)
  exact ⟨V,hOpen,hIn,D,⟨r,hr,hb,hR⟩,hf0,k,E₁,E₂,back n,
    nonzero,kn,scr,(phys m n).trans c1,(phys U n).trans c2,(phys W n).trans c3,(phys n n).trans c4,st,ub m,law⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.every_true_visible_ordinary_future_event_owns_a_native_null_screen_frame_normalized_on_the_exact_original_defining_height_and_stationary_field
