import TOD2_REALIZATION_ACTUAL_WRITTEN_INVERSE_TRANSPORTS_SAME_COVARIANT_FIELDS_R4
import TOD2_REALIZATION_ACTUAL_ELECTROVAC_TRUE_NONSINGULAR_LOCAL_CHART_R2
import TOD2_NORM_HARMONIC_ACTUAL_ORBIT_INVERSE_CINFTY_R2
import TOD2_REALIZATION_ACTUAL_ELECTROVAC_OPEN_GERM_REWRITE

/-! Reverse transport of genuine coordinate tensors across a
locally nonsingular chart. The same selected inverse provides the
smooth germ and both exact pullbacks; the equations are not reset. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter Function TopologicalSpace
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
local notation "E" => SpaceTimeModel

theorem actual_local_written_inverse_is_smooth_where_original_derivative_is_bijective
    (W:E→E) (P:OpenPartialHomeomorph E E) (matchW:∀z,P z=W z)
    (y:E) (Y:y∈P.target) (S:ContDiffAt ℝ ∞ W (P.symm y))
    (J:Bijective (fderiv ℝ W (P.symm y))) :
    ContDiffAt ℝ ∞ P.symm y := by
  let x:=P.symm y
  have X:x∈P.source:=P.map_target Y
  have WX:W x=y:=(matchW x).symm.trans (P.right_inv Y)
  let A: E≃L[ℝ]E := (LinearEquiv.ofBijective (fderiv ℝ W x).toLinearMap J).toContinuousLinearEquiv
  have D : HasFDerivAt W A.toContinuousLinearMap x:=
    (S.differentiableAt (by simp)).hasFDerivAt
  let B:=S.localInverse D (by simp)
  have Bx : B y=x := WX ▸ S.localInverse_apply_image D (by simp)
  have SC : ContDiffAt ℝ ∞ B y := WX ▸ S.to_localInverse D (by simp)
  have RI : ∀ᶠ z in 𝓝 y,W (B z)=z := WX ▸
    (S.hasStrictFDerivAt' D (by simp)).eventually_right_inverse
  have BC : ∀ᶠ z in 𝓝 y,B z∈P.source :=
    (SC.continuousAt.eventually (P.open_source.mem_nhds (Bx.symm ▸ X)))
  have YC : ∀ᶠ z in 𝓝 y,z∈P.target := P.open_target.mem_nhds Y
  apply SC.congr_of_eventuallyEq
  filter_upwards [RI,BC,YC] with z Rz Z₁ Z₂
  exact P.injOn (P.map_target Z₂) Z₁ ((P.right_inv Z₂).trans ((matchW (B z)).trans Rz).symm)

theorem actual_receiving_electrovac_from_same_source_inverse_and_two_open_pulls
    (W:E→E) (P:OpenPartialHomeomorph E E) (matchW:∀z,P z=W z)
    (Ω V:Set E) (op:IsOpen Ω) (v:IsOpen V) (vt:V⊆P.target)
    (maps:MapsTo P.symm V Ω)
    (S:ContDiffOn ℝ ∞ W Ω) (J:∀x∈Ω,Bijective (fderiv ℝ W x))
    (g F g₀ F₀:Cov2)
    (gG:EqOn (actualCoordinatePull W g) g₀ Ω)
    (fG:EqOn (actualCoordinatePull W F) F₀ Ω)
    (G:∀i j,ContDiffOn ℝ ∞ (fun z=>g₀ z i j) Ω)
    (A:∀i j,ContDiffOn ℝ ∞ (fun z=>F₀ z i j) Ω)
    (sym:∀x,(g₀ x).transpose=g₀ x) (alt:∀x∈Ω,(F₀ x).transpose= -F₀ x)
    (neg:∀x∈Ω,(g₀ x).det<0) (Eq:∀x∈Ω,EinsteinMaxwellAt g₀ F₀ x)
    (y:E) (Y:y∈V) : EinsteinMaxwellAt g F y := by
  let e:=P.symm
  have C (z:E) (h:z∈V) : ContDiffAt ℝ ∞ e z :=
    actual_local_written_inverse_is_smooth_where_original_derivative_is_bijective W P matchW z
      (vt h) ((S _ (maps h)).contDiffAt (op.mem_nhds (maps h))) (J _ (maps h))
  have backed (z:E) (h:z∈V) (B B₀:Cov2)
      (H:EqOn (actualCoordinatePull W B) B₀ Ω) :
      actualCoordinatePull e B₀ z=B z∧(actualChartJacobian e z).det≠0 := by
    have R : (W∘e)=ᶠ[𝓝 z]id := by
      have Vz : ∀ᶠ w in 𝓝 z,w∈P.target := P.open_target.mem_nhds (vt h)
      exact Vz.mono fun w hw=>(matchW (e w)).symm.trans (P.right_inv hw)
    exact actual_written_inverse_germ_returns_same_covariant_fields W e B B₀ z
      ((C z h).differentiableAt (by simp))
      (((S _ (maps h)).contDiffAt (op.mem_nhds (maps h))).differentiableAt (by simp))
      R (H (maps h)).symm
  have U := actual_EinsteinMaxwell_pull_from_nonsingular_true_local_chart g₀ F₀ e V Ω v op
    (fun z Z=>(C z Z).contDiffWithinAt) maps G A sym alt neg Eq y Y (backed y Y g g₀ gG).2
  exact (converse_actual_electrovac_rewrites_same_open_overlap _ _ g F V v
    (fun z Z=>(backed z Z g g₀ gG).1) (fun z Z=>(backed z Z F F₀ fG).1) y Y).1 U

end
end EMClassification.Tod3.ChartCovariance
#print axioms EMClassification.Tod3.ChartCovariance.actual_local_written_inverse_is_smooth_where_original_derivative_is_bijective
#print axioms EMClassification.Tod3.ChartCovariance.actual_receiving_electrovac_from_same_source_inverse_and_two_open_pulls
