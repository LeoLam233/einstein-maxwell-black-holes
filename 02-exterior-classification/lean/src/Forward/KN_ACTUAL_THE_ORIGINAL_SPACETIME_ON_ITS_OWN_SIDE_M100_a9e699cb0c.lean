import integration_tod3.RestActualOriginalPhysicalEndReceipt
import TOD2_NORM_ACTUAL_CHART_MAXWELL_C1_CONTRACTIONS_R5
import integration_tod3.StationaryActualGenericChartMetric
import TOD4_GLOBAL_ERNS_TWIST_PRIMITIVE_R3
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
local notation "E" => SpaceTimeModel

theorem kn_actual_a_native_spacetime_covector_from_contracting_any_genuine_two_tensor_with_the_original_Killing_field_is_read_in_its_full_written_chart
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (B:MetricField M) (z:E) (hz:z∈(extChartAt STModel p).target):
    physicalOneCoord B H.T p z=chartB (coordTensor B p) z (writtenGenerator H.flow p z):=by
  apply ContinuousLinearMap.ext
  intro u
  rw [chartB_physical,writtenGenerator_eq_actual H p z hz]
  change B _ (H.T _) _=B _ _ _
  rw [physicalTangent_chart_right_inverse p z hz]
  rfl

theorem kn_actual_a_single_original_physical_ADM_receipt_on_a_native_ambient_chart_identifies_its_three_true_primitive_differentials_with_explicit_smooth_fixed_sign_Maxwell_and_Komar_rows_on_every_event_of_the_registered_original_side
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (p:M) (sign:ℝ):
    let χ:=extChartAt STModel p
    let V:=writtenGenerator H.flow p
    let G:=coordTensor H.g p
    let F:=coordTensor H.F p
    let K:=actualExteriorOne (fun y=>H.g y (H.T y))
    let e:=fun z:E=>chartB F z (V z)
    let b:=fun z:E=>chartB (writtenFixedHodge G F sign) z (V z)
    let omRow:=fun z:E=>chartB (writtenFixedHodge G (coordTensor K p) sign) z (V z)
    ContDiffOn ℝ ∞ e χ.target ∧ ContDiffOn ℝ ∞ b χ.target ∧ ContDiffOn ℝ ∞ omRow χ.target ∧
      ∀z∈χ.target,χ.symm z∈H.outside→D.orientation.sign p z=sign→
        HasFDerivAt (D.electric ∘ χ.symm) (e z) z ∧ HasFDerivAt (D.magnetic ∘ χ.symm) (b z) z ∧
        HasFDerivAt (D.twist ∘ χ.symm) (omRow z-(2:ℝ) • ((D.electric (χ.symm z)) • b z-(D.magnetic (χ.symm z)) • e z)) z:=by
  intro χ V G F K e b omRow
  have O:IsOpen χ.target:=isOpen_extChartAt_target p
  have vg(z:E) (hz:z∈χ.target):ContDiffAt ℝ ∞ V z:=by
    have reg:=H.norm_original_written_flow_smooth p hz
    have base:ContDiffAt ℝ ∞ (fun y:E=>((0:ℝ),y)) z:=contDiffAt_const.prodMk contDiffAt_id
    exact ((reg.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).comp z base
  have hg:=actualWrittenMetric_coefficient_contDiffOn H.g H.g_smooth p
  have hf:=actualWrittenMetric_coefficient_contDiffOn H.F H.F_smooth p
  have det(z:E) (hz:z∈χ.target):(G z).det<0:=actualWritten_lorentz_det_negative H.g H.lorentz p hz
  have smoothRow(B:Cov2) (bs:∀i j,ContDiffOn ℝ ∞ (fun y=>B y i j) χ.target):
      ContDiffOn ℝ ∞ (fun z=>chartB B z (V z)) χ.target:=by
    intro z hz
    exact ((((StationaryRicci.actual_chartMetricCLM_smooth B χ.target bs) z hz).contDiffAt (O.mem_nhds hz)).clm_apply (vg z hz)).contDiffWithinAt
  have ks(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>coordTensor K p z i j) χ.target:=by
    intro z hz
    have one(k:Ix4):ContDiffAt ℝ ∞ (fun z=>writtenKillingOne G V z k) z:=
      (((((StationaryRicci.actual_chartMetricCLM_smooth G χ.target hg) z hz).contDiffAt (O.mem_nhds hz)).clm_apply (vg z hz)).clm_apply contDiffAt_const)
    have jet(k l:Ix4):ContDiffAt ℝ ∞ (fun y=>chartPartial (fun u=>writtenKillingOne G V u k) y l) z:=
      ((one k).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    have written:ContDiffAt ℝ ∞ (fun u=>writtenKillingTwo G V u i j) z:=(jet j i).sub (jet i j)
    have eq:(fun u=>coordTensor K p u i j)=ᶠ[𝓝 z] fun u=>writtenKillingTwo G V u i j:=by
      filter_upwards [O.mem_nhds hz] with u hu
      exact actualKillingTwo_is_exteriorOne H p u hu i j
    exact (written.congr_of_eventuallyEq eq).contDiffWithinAt
  refine ⟨smoothRow F hf,smoothRow _ (norm_actual_written_fixed_Hodge_coefficients_CTop_on χ.target G F sign hg hf det),
    smoothRow _ (norm_actual_written_fixed_Hodge_coefficients_CTop_on χ.target G (coordTensor K p) sign hg ks det),?_⟩
  intro z hz hD hs
  have raw(B:MetricField M):physicalOneCoord B H.T p z=chartB (coordTensor B p) z (V z):=
    kn_actual_a_native_spacetime_covector_from_contracting_any_genuine_two_tensor_with_the_original_Killing_field_is_read_in_its_full_written_chart H p B z hz
  have dual(B:MetricField M):physicalOneCoord (actualOrientedDual D.orientation H.g B) H.T p z=
      chartB (writtenFixedHodge G (coordTensor B p) sign) z (V z):=by
    rw [raw]
    have ent(i j:Ix4):coordTensor (actualOrientedDual D.orientation H.g B) p z i j=
        writtenFixedHodge G (coordTensor B p) sign z i j:=by
      rw [actualOrientedDual_chart_receipt D.orientation H.g B H.lorentz p z hz hD i j,hs];rfl
    apply ContinuousLinearMap.ext
    intro u
    rw [chartB_eval,chartB_eval]
    simp_rw [ent]
  have de:=actualOriginalPrimitive_chartDerivative H H.F D.electric p z hz (D.dElectric _ hD)
  have db:=actualOriginalPrimitive_chartDerivative H _ D.magnetic p z hz (D.dMagnetic _ hD)
  have dw:=actualOriginalPrimitive_chartDerivative H _ D.twist p z hz (D.dTwist _ hD)
  rw [raw H.F] at de
  rw [dual H.F] at db
  rw [actualCorrectedTwist_chart_expansion,raw H.F,dual H.F,dual K] at dw
  exact ⟨de,db,dw⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_single_original_physical_ADM_receipt_on_a_native_ambient_chart_identifies_its_three_true_primitive_differentials_with_explicit_smooth_fixed_sign_Maxwell_and_Komar_rows_on_every_event_of_the_registered_original_side
