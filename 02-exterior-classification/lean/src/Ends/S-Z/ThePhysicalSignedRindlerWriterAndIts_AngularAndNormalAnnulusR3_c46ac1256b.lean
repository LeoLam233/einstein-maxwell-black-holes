import C30RSeatEndsTheTrueAngularBlowupOfASignedNondegenerateRoomCancelsBothPowersOfThePhysicalRadiusInItsActualFourDimensionalPullbackR2
import C30RSeatEndsTheCompactGenuineNormalBlowupHasUniformFirstJetErrorFromItsActualSignedValueAndFirstDerivativeOnTheUnmovedAngularFootR3
namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Matrix ClassificationInput Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "A4" => (Matrix Ix4 Ix4 ℝ)
local notation "Z" => (ℝ × ((ℝ × E) × E))
local notation "Ω" => (ℝ×ℝ)

/-- The metric coefficients are pulled back by the physical two-column
Jacobian and the same angular columns at both endpoints; only the point at
which the metric is evaluated changes. -/
def originalRindlerPhysicalAngularZoom (g:ℝ→Cov2) (ψ v:E→E) (q:Z):A4:=
 let P:=normalizedRindlerShapeJacobian ψ q.2.2
 P.transpose*g q.2.1.1 (q.2.1.2+q.1 • v q.2.2)*P

private theorem zoomSmooth (g:ℝ→Cov2)(ψ v:E→E)(p:(ℝ×E)×E)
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

theorem a_true_signed_physical_rindler_metric_has_linear_first_jet_error_against_its_own_angular_axis_model_after_the_actual_normal_and_angular_blowup
    (g:ℝ→Cov2)(K:Set ((ℝ×E)×E))(kc:IsCompact K)(ψ v:E→E)(ps:ContDiff ℝ ∞ ψ)(vs:ContDiff ℝ ∞ v)
    (gs:∀p∈K,∀i j:Ix4,ContDiffAt ℝ ∞ (fun u:ℝ×E=>g u.1 u.2 i j) p.1):
    let G:=originalRindlerPhysicalAngularZoom g ψ ψ
    let H:=originalRindlerPhysicalAngularZoom g ψ v
    ∃η>0,∃B≥0,∀ε∈Icc (0:ℝ) η,∀p∈K,‖originalNormalBlowupMetricJet G (ε,p)-originalNormalBlowupMetricJet H (ε,p)‖≤B*ε:=by
  intro G H
  apply a_jointly_smooth_actual_normal_blowup_and_its_model_with_the_same_angular_foot_have_a_uniform_linear_error_in_the_full_rescaled_metric_first_jet K kc G H
  · intro p hp;exact ⟨zoomSmooth g ψ ψ p ps ps (gs p hp),zoomSmooth g ψ v p ps vs (gs p hp)⟩
  · intro p hp
    exact Filter.Eventually.of_forall (fun z=>by simp [G,H,originalRindlerPhysicalAngularZoom])

variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

theorem the_literal_genuine_signed_rim_of_each_counted_mixed_end_and_its_own_axis_screen_have_one_scaled_C_one_error_bound_on_every_compact_true_angular_blowup
    {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
    {Y:Ω×C→M}{κ:ℝ}{i:C}{A:OriginalCountedPhysicalRindlerPatch H Y κ i}
    (B:OriginalCountedSignedSharpRindlerRoom Q adm A)(μ ν:ℝ)
    (Z₀:Set E)(zc:IsCompact Z₀):
    let K:=(Icc (0:ℝ) 1 ×ˢ B.K) ×ˢ Z₀
    let ψ:=actualTwoRatioRindlerShape μ ν κ
    let actual:=originalRindlerPhysicalAngularZoom B.g ψ ψ
    let model:=originalRindlerPhysicalAngularZoom B.g ψ actualRindlerAngularIncrement
    ∃η>0,∃V≥0,∀ε∈Icc (0:ℝ) η,∀p∈K,
      ‖originalNormalBlowupMetricJet actual (ε,p)-originalNormalBlowupMetricJet model (ε,p)‖≤V*ε:=by
  intro K ψ actual model
  obtain ⟨p₁,p₂⟩:=both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ
  apply a_true_signed_physical_rindler_metric_has_linear_first_jet_error_against_its_own_angular_axis_model_after_the_actual_normal_and_angular_blowup
    B.g K ((isCompact_Icc.prod B.compact_foot).prod zc) ψ actualRindlerAngularIncrement p₁ p₂
  intro p hp k l
  have h:p.1.2∈B.O:=by simpa only [zero_smul,add_zero] using B.inside p.1.2 hp.1.2 0 ⟨le_rfl,B.pos.le⟩
  exact B.signed p.1.1 hp.1.1 _ h k l

#print axioms the_literal_genuine_signed_rim_of_each_counted_mixed_end_and_its_own_axis_screen_have_one_scaled_C_one_error_bound_on_every_compact_true_angular_blowup
end
end EMClassification.C30RSeatEnds
