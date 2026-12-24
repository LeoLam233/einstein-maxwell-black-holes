import C30RSeatEndsThePhysicalSignedRindlerWriterAndItsAxisCapHaveUniformLinearFirstJetErrorOnTheSameTrueShrinkingAngularAndNormalAnnulusR3
import C30RSeatEndsTheExactLocalStationaryADMNonlinearSwitchRecoversAnySymmetricTemporalPhysicalModelOnTheDiagonalWithoutAssumingThatTheExteriorCoreHasAlreadyBeenFilled

namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Matrix ClassificationInput Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "A4" => (Matrix Ix4 Ix4 ℝ)
local notation "Z" => (ℝ × ((ℝ × E) × E))
local notation "Ω" => (ℝ×ℝ)

theorem each_original_signed_rindler_metric_read_in_its_own_two_normal_and_actual_angular_zoom_is_jointly_smooth_at_its_unshrunk_foot (g:ℝ→Cov2)(ψ v:E→E)(p:(ℝ×E)×E)
    (ps:ContDiff ℝ ∞ ψ)(vs:ContDiff ℝ ∞ v)
    (gs:∀i j:Ix4,ContDiffAt ℝ ∞ (fun u:ℝ×E=>g u.1 u.2 i j) p.1):
    ContDiffAt ℝ ∞ (originalRindlerPhysicalAngularZoom g ψ v) (0,p):=by
  let r:=fun q:Z=>(q.2.1.1,q.2.1.2+q.1 • v q.2.2)
  have rc:ContDiff ℝ ∞ r:=by dsimp only [r];fun_prop
  have r0:r (0,p)=p.1:=by simp [r]
  have raw(i j:Ix4):ContDiffAt ℝ ∞ (fun q:Z=>g (r q).1 (r q).2 i j) (0,p):=by
    have orig:ContDiffAt ℝ ∞ (fun b:ℝ×E=>g b.1 b.2 i j) (r (0,p)):=r0.symm ▸ gs i j
    exact orig.comp _ rc.contDiffAt
  have jac(i j:Ix4):ContDiffAt ℝ ∞ (fun q:Z=>normalizedRindlerShapeJacobian ψ q.2.2 i j) (0,p):=by
    have j0:ContDiffAt ℝ ∞ (fun x:E=>fderiv ℝ ψ x (eAxis j)) p.2:=
      (ps.contDiffAt.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    have zc:ContDiffAt ℝ ∞ (fun q:Z=>q.2.2) (0,p):=by fun_prop
    have jc:ContDiffAt ℝ ∞ (fun q:Z=>fderiv ℝ ψ q.2.2 (eAxis j)) (0,p):=by
      exact ContDiffAt.comp (g:=fun x:E=>fderiv ℝ ψ x (eAxis j)) (f:=fun q:Z=>q.2.2) (0,p) j0 zc
    exact (axisRead i).contDiff.contDiffAt.comp (0,p) jc
  refine contDiffAt_pi.mpr (fun i=>contDiffAt_pi.mpr (fun j=>?_))
  change ContDiffAt ℝ ∞ (fun q:Z=>
    ∑k:Ix4,(∑l:Ix4,normalizedRindlerShapeJacobian ψ q.2.2 l i*g (r q).1 (r q).2 l k)*
      normalizedRindlerShapeJacobian ψ q.2.2 k j) (0,p)
  exact ContDiffAt.sum (fun k _=>(ContDiffAt.sum (fun l _=>(jac l i).mul (raw l k))).mul (jac k j))


/-- The nonlinear cutoff is taken on the two actual zooms.  At zero normal scale
their spatial germs agree (the angular chart is still allowed to move).
Thus no compact chamber for a separately chosen approximation is an input. -/
theorem the_same_two_true_signed_rindler_zooms_pay_the_full_first_jet_of_their_nonlinear_temporal_ADM_interpolation_on_a_compact_physical_ratio_window
 (g:ℝ→Cov2)(K:Set ((ℝ×E)×E))(kc:IsCompact K)(ψ v:E→E)(ps:ContDiff ℝ ∞ ψ)(vs:ContDiff ℝ ∞ v)
 (gs:∀p∈K,∀i j:Ix4,ContDiffAt ℝ ∞ (fun u:ℝ×E=>g u.1 u.2 i j) p.1)
 (sy:∀p∈K,Matrix.transpose (g p.1.1 p.1.2)=g p.1.1 p.1.2)
 (χ:E→ℝ)(cs:ContDiff ℝ ∞ χ)
 (safe:∀p∈K,originalRindlerPhysicalAngularZoom g ψ v (0,p)∈genuineTemporalTerminalMatrixRoom):
 let raw:=originalRindlerPhysicalAngularZoom g ψ ψ
 let cap:=originalRindlerPhysicalAngularZoom g ψ v
 let mix:=fun w:Z=>c30rTod5GenuineNativeTemporalCutoff (raw w) (cap w) (χ w.2.2)
 ∃δ>0,∃C≥0,∀ε∈Icc (0:ℝ) δ,∀p∈K,
   ‖originalNormalBlowupMetricJet mix (ε,p)-originalNormalBlowupMetricJet cap (ε,p)‖≤C*ε:=by
 intro raw cap mix
 obtain ⟨mo,op,ms,_⟩:=the_same_nonlinear_physical_ADM_rim_switch_and_its_actual_first_jet_are_smooth_on_their_own_open_temporal_Lorentz_room
 have ident (p:ℝ×E)(w:E):raw (0,p,w)=cap (0,p,w):=by
   simp only [raw,cap,originalRindlerPhysicalAngularZoom,zero_smul,add_zero]
 have cs0 (p: (ℝ×E)×E)(hp:p∈K):ContDiffAt ℝ ∞ cap (0,p):=
   each_original_signed_rindler_metric_read_in_its_own_two_normal_and_actual_angular_zoom_is_jointly_smooth_at_its_unshrunk_foot g ψ v p ps vs (gs p hp)
 apply a_jointly_smooth_actual_normal_blowup_and_its_model_with_the_same_angular_foot_have_a_uniform_linear_error_in_the_full_rescaled_metric_first_jet K kc mix cap
 · intro p hp
   have cc:=cs0 p hp
   have a:=each_original_signed_rindler_metric_read_in_its_own_two_normal_and_actual_angular_zoom_is_jointly_smooth_at_its_unshrunk_foot g ψ ψ p ps ps (gs p hp)
   let both:=fun w:Z=>(raw w,cap w,χ w.2.2)
   have zz:ContDiffAt ℝ ∞ (fun w:Z=>w.2.2) (0,p):=by fun_prop
   have ch:ContDiffAt ℝ ∞ both (0,p):=a.prodMk (cc.prodMk (cs.contDiffAt.comp _ zz))
   have inside:both (0,p)∈genuineTemporalTerminalSwitchRoom:=by
     refine ⟨?_,safe p hp,Set.mem_univ _⟩
     change raw (0,p.1,p.2)∈genuineTemporalTerminalMatrixRoom
     rw [ident];exact safe p hp
   exact ⟨(ms.contDiffAt (op.mem_nhds inside)).comp _ ch,cc⟩
 · intro p hp
   have cc:ContinuousAt (fun w:E=>cap (0,p.1,w)) p.2:=by
     let ins:=fun w:E=>((0:ℝ),p.1,w)
     have ic:ContinuousAt ins p.2:=by dsimp only [ins];fun_prop
     exact ContinuousAt.comp (g:=cap) (f:=ins) (x:=p.2) (cs0 p hp).continuousAt ic
   filter_upwards [cc.preimage_mem_nhds (mo.mem_nhds (safe p hp))] with w hw
   change c30rTod5GenuineNativeTemporalCutoff (raw (0,p.1,w)) (cap (0,p.1,w)) (χ w) = cap (0,p.1,w)
   rw [ident]
   have sym:Matrix.transpose (cap (0,p.1,w))=cap (0,p.1,w):=by
     simp only [cap,originalRindlerPhysicalAngularZoom,zero_smul,add_zero,Matrix.transpose_mul,Matrix.transpose_transpose,sy p hp,Matrix.mul_assoc]
   have live:cap (0,p.1,w)∈genuineTemporalTerminalMatrixRoom:=hw
   exact the_actual_diagonal_end_metric_is_fixed_by_the_nonlinear_lapse_gram_and_shift_interpolation_on_its_own_temporal_room_without_any_assumption_on_the_rest_of_the_core _ _ (isUnit_iff_ne_zero.mpr live.1.ne) sym live.2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_two_true_signed_rindler_zooms_pay_the_full_first_jet_of_their_nonlinear_temporal_ADM_interpolation_on_a_compact_physical_ratio_window
