import TOD2_NORM_ACTUAL_PHASE_AFFINE_TWIST_R3

/-! To use the true normalized metric equations with a
single Green primitive the actual twist must scale twice,
whereas electric/magnetic contractions scale once. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Matrix BigOperators Manifold Topology ContDiff
noncomputable section
set_option maxRecDepth 4840
set_option maxHeartbeats 4100000
local notation "V4" => SpaceTimeModel

def normNativeSourceTwist (G:Cov2) (o:ℝ) : SectionCovector V4 :=
  fun z=>chartB (writtenFixedHodge G (normNativeSourceTimeTwo G) o) z (eAxis 0)

theorem norm_actual_phase_twist_from_same_metric_double_scale
    (P:V4→V4) (G G':Cov2) (x:V4) (a s:ℝ) (hs:s=1∨s= -1)
    (p:ContDiffAt ℝ 2 P x) (r:DifferentiableAt ℝ (normNativeSourceTimeOne G) (P x))
    (gd:(G (P x)).det<0) (O:0<s*(fluxTransferMatrix (fderiv ℝ P x)).det)
    (near:∀ᶠ y in 𝓝 x,fderiv ℝ P y (eAxis 0)=a⁻¹ • eAxis 0 ∧
      let J := fluxTransferMatrix (fderiv ℝ P y)
      G' y=Jᵀ*G (P y)*J) :
    normNativeSourceTwist G' 1 x=(s*(a⁻¹)^2) • sectionPullOne P (normNativeSourceTwist G 1) x := by
  let J := fluxTransferMatrix (fderiv ℝ P x)
  let K := normNativeSourceTimeTwo G
  let X : Cov2 := fun _=>Jᵀ*K (P x)*J
  have S : normNativeSourceTimeTwo G' x=a⁻¹ • X x :=
    (norm_actual_native_KillingTwo_under_time_rescale P G G' x a p r near).2
  have Ω : normNativeSourceTwist G' 1 x=
      a⁻¹ • chartB (writtenFixedHodge G' X 1) x (eAxis 0) := by
    apply norm_chart_covector_eq_from_axes
    intro j
    change chartB (writtenFixedHodge G' (normNativeSourceTimeTwo G') 1) x (eAxis 0) (eAxis j)=
      (a⁻¹ • chartB (writtenFixedHodge G' X 1) x (eAxis 0)) (eAxis j)
    simp only [chartB_axes,_root_.smul_apply,smul_eq_mul]
    rw [writtenFixedHodge_eq_physical,writtenFixedHodge_eq_physical,S]
    exact norm_actual_phase_Hodge_linearity_constant (G' x) (X x) a⁻¹ 0 j
  have Gₓ := near.self_of_nhds
  have T := (norm_actual_phase_scaled_electric_and_magnetic_rows P G K G' X x a s
    Gₓ.1 hs O gd Gₓ.2 rfl).2
  rw [Ω,T,smul_smul]
  change (a⁻¹*(s*a⁻¹)) • sectionPullOne P (normNativeSourceTwist G 1) x=_
  rw [show a⁻¹*(s*a⁻¹)=s*(a⁻¹)^2 by ring]

end
end EMClassification
#print axioms EMClassification.norm_actual_phase_twist_from_same_metric_double_scale
