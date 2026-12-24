import TOD6_HORIZON_GENERATOR_ACTUAL_SAME_ORDINARY_STATIONARY_BARRIER_R2
import TOD6_HORIZON_NULL_RADICAL_R3
import TOD6_OTHER_END_ACTUAL_THE_SAME_ORIGINAL_SMOOTH_BOX_READS_THE_TRUE_GRAPH_AND_NULL_ORBIT_TANGENT_AT_EVERY_MOVING_NONCENTRAL_HORIZON_POINT_R2
import TOD6_OTHER_END_ACTUAL_TWO_REAL_TANGENT_COVECTORS_WITH_THE_SAME_NULL_HYPERPLANE_DIFFER_BY_A_NONZERO_SCALAR
import TOD6_OTHER_END_ACTUAL_THE_TRUE_SCREEN_VELOCITY_RECONSTRUCTS_FROM_ITS_THREE_WRITTEN_COMPONENTS_ON_THE_ORIGINAL_SMOOTH_NULL_GRAPH
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

/-- Throughout one genuine original ordinary room the orthogonal complement
of a moving null generator is precisely the tangent plane of the same graph.
The three parameters for unlifted physical screen vectors are read by the
actual chart and the fixed spatial projection, not by a new frame choice. -/
theorem other_end_actual_original_orthogonal_screen_reconstructs_as_graph_tangents_at_every_moving_center_in_the_same_room
    (D:H.ActualHorizonGraphBox p V) (hD:D.OriginalSmoothPhysicalHorizon) :
    let e := extChartAt STModel p
    let o := e p
    let X := fun u:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b u,u)
    ∃ R>0, ∀ x∈ball (0:SpaceModel) R, ∀ q:M, q∈e.source → e q=o+D.L (X x) →
      X x∈ball (0:SpaceTimeModel) D.R → ∀ k:TVec q, H.g q k k=0 → H.g q k (H.timeDirection q)≠0 →
      ∀ γ:ℝ→M, γ 0=q → ContinuousAt γ 0 → (∀ᶠ s in 𝓝 (0:ℝ), γ s∈H.HplusClosed) →
      HasDerivAt (fun s => e (γ s)) (chartForward p q k) 0 →
      ∀ w:TVec q, H.g q k w=0 → let v := D.L.symm (chartForward p q w)
        fderiv ℝ X x (nullAreaGraphProjection v)=v := by
  dsimp only
  obtain ⟨R,hR,hb,hgeo⟩ := hD
  refine ⟨R,hR,?_⟩
  intro x hx q hq heq hxR k hk hFuture γ h0 hc hH hVel w hw
  let e := extChartAt STModel p
  let o := e p
  let X := fun u:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b u,u)
  let G := nullFluxBoxMetric (coordTensor H.g p) o D.L
  let f := horizonActualGraphDefining D.b
  let m := chartGradient G f (X x)
  let Q := chartB G (X x)
  let u := fun v:TVec q => D.L.symm (chartForward p q v)
  have hX : D.L.symm (e q-o)=X x := by rw [heq,add_sub_cancel_left,D.L.symm_apply_apply]
  have hb' : DifferentiableAt ℝ D.b x := (hb.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hf : DifferentiableAt ℝ f (X x) := (horizon_actual_graph_defining_fderiv D.b x hb').2.differentiableAt
  have hDiff : DifferentiableAt ℝ f (D.L.symm (e q-o)) := hX.symm ▸ hf
  have hTan := D.other_end_actual_velocity_of_a_true_ordinary_horizon_orbit_is_in_the_same_noncentral_graph_kernel
    q hq k γ h0 hc hH hVel (hX.symm ▸ hxR) hDiff
  change fderiv ℝ f (D.L.symm (e q-o)) (u k)=0 at hTan
  rw [hX] at hTan
  have hz : o+D.L (X x)∈e.target := heq ▸ e.map_source hq
  have hMet := (H.actual_horizon_affine_connection_and_jet p o D.L hz).1
  have hDet : IsUnit (G (X x)).det := isUnit_iff_ne_zero.mpr
    (nullArea_affineMetric_det_negative _ _ _ _ (actualWritten_lorentz_det_negative H.g H.lorentz p hz)).ne
  have hhm : Q m m=0 := (hgeo x hx).1
  have hGrad (v:SpaceTimeModel) : Q m v=fderiv ℝ f (X x) v :=
    (hMet.symm _ _).trans (chartGradient_pair G f (X x) v hDet)
  have hVert : fderiv ℝ f (X x) (eAxis 0)=1 := horizon_graph_gradient_defining_vertical_unit D.b x hb'
  have hRead (v w:TVec q) : Q (u v) (u w)=H.g q v w := by
    dsimp only [Q,G,u]
    rw [nullFluxBoxMetric_bilinear,D.L.apply_symm_apply,D.L.apply_symm_apply,←heq]
    rw [chartB_read_at_source _ p q hq,chartBackward_forward p q hq v,chartBackward_forward p q hq w]
  obtain ⟨W,hW⟩ := horizon_actual_affine_written_Lorentz_frame H.g H.lorentz p o (X x) D.L hz
  obtain ⟨U,F,hS⟩ := horizon_lightScreen_from_written_Lorentz_frame Q W hW m
  have hRad := horizon_null_radical_of_zero_square Q m U F (u k) hS hMet.symm hhm (t:=eAxis 0)
    (by rw [hGrad,hVert]; exact one_ne_zero) ((hGrad (u k)).trans hTan) ((hRead k k).trans hk)
  obtain ⟨hc₀,hProp⟩ := other_end_actual_nonzero_covector_annihilating_a_unit_defining_kernel_is_a_nonzero_scalar_multiple
    (fderiv ℝ f (X x)) (Q (u k)) (eAxis 0) (u (H.timeDirection q)) hVert
    (fun he => hFuture ((hRead k _).symm.trans he)) (fun v hv => hRad v ((hGrad v).trans hv))
  have hww : Q (u k) (u w)=0 := (hRead k w).trans hw
  have hprod := (hProp (u w)).symm.trans hww
  exact other_end_actual_written_null_sheet_tangent_reconstructs_from_its_spatial_components D.b hb' (u w)
    ((mul_eq_zero.mp hprod).resolve_left hc₀)

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.other_end_actual_original_orthogonal_screen_reconstructs_as_graph_tangents_at_every_moving_center_in_the_same_room
