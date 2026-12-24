import TOD2_NORM_ACTUAL_PHASE_ROW_PULL_SCALE
import TOD2_NORM_SAME_ORIENTATION_TWIST_TIME_RESCALE_R6
import TOD2_NORM_ACTUAL_HODGE_PHASE_COEFFICIENTS_R5
import TOD4_KOMAR_ACTUAL_TWO_R2

/-! On the same physical phase, scaling the genuine time
generator multiplies the one-form once and its twist twice.
The sign is the single fixed orientation sign (also used
on the Maxwell dual), not an independent chart convention. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4740
set_option maxHeartbeats 4200000
local notation "V4" => SpaceTimeModel

def normNativeSourceTimeOne (G:Cov2) : SectionCovector V4 :=
  fun y=>chartB G y (eAxis 0)

def normNativeSourceTimeTwo (G:Cov2) : Cov2 :=
  fun y i j=>sectionExteriorAt (normNativeSourceTimeOne G) y (eAxis i) (eAxis j)

theorem norm_actual_native_KillingTwo_is_longitudinal_exterior
    (G:Cov2) (z:V4) (h:DifferentiableAt ℝ (normNativeSourceTimeOne G) z) (i j:Ix4) :
    writtenKillingTwo G (fun _=>eAxis 0) z i j=normNativeSourceTimeTwo G z i j := by
  let A := normNativeSourceTimeOne G
  have L (i j:Ix4) :
      chartPartial (fun y=>A y (eAxis j)) z i=fderiv ℝ A z (eAxis i) (eAxis j) := by
    have D := (h.hasFDerivAt.clm_apply (hasFDerivAt_const (eAxis j) z)).fderiv
    have D' := congrArg (fun T:V4→L[ℝ]ℝ=>T (eAxis i)) D
    simpa [A,chartPartial] using D'
  unfold writtenKillingTwo dOne normNativeSourceTimeTwo sectionExteriorAt
  exact congrArg₂ (·-·) (L i j) (L j i)

theorem norm_actual_native_KillingTwo_under_time_rescale
    (P:V4→V4) (G G':Cov2) (x:V4) (a:ℝ)
    (p:ContDiffAt ℝ 2 P x) (r:DifferentiableAt ℝ (normNativeSourceTimeOne G) (P x))
    (near:∀ᶠ y in 𝓝 x,fderiv ℝ P y (eAxis 0)=a⁻¹ • eAxis 0 ∧
      let J := fluxTransferMatrix (fderiv ℝ P y)
      G' y=Jᵀ*G (P y)*J) :
    DifferentiableAt ℝ (normNativeSourceTimeOne G') x ∧
    let J := fluxTransferMatrix (fderiv ℝ P x)
    normNativeSourceTimeTwo G' x=a⁻¹ • (Jᵀ*normNativeSourceTimeTwo G (P x)*J) := by
  let A := normNativeSourceTimeOne G
  let B := normNativeSourceTimeOne G'
  have eq : B=ᶠ[𝓝 x](fun y=>a⁻¹ • sectionPullOne P A y) := by
    filter_upwards [near] with y hy
    exact norm_actual_phase_scaled_time_row_pull P G G' y a hy.1 hy.2
  have dP := (p.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have dA : DifferentiableAt ℝ (sectionPullOne P A) x :=
    (r.comp x (p.differentiableAt (by decide))).clm_comp dP
  refine ⟨(dA.const_smul a⁻¹).congr_of_eventuallyEq eq,?_⟩
  intro J
  ext i j
  have q :
      sectionExteriorAt B x (eAxis i) (eAxis j)=
      sectionExteriorAt (fun y=>a⁻¹ • sectionPullOne P A y) x (eAxis i) (eAxis j) := by
    unfold sectionExteriorAt
    rw [eq.fderiv_eq]
  have orig (u v:V4) :
      chartB (normNativeSourceTimeTwo G) (P x) u v=sectionExteriorAt A (P x) u v := by
    let C := chartB (normNativeSourceTimeTwo G) (P x)
    let D := sectionExteriorAt A (P x)
    have row (i:Ix4) : C (eAxis i)=D (eAxis i) :=
      norm_chart_covector_eq_from_axes (fun _=>C (eAxis i)) (fun _=>D (eAxis i)) (P x)
        (fun j=>chartB_axes (normNativeSourceTimeTwo G) (P x) i j)
    have line : C.flip v=D.flip v :=
      norm_chart_covector_eq_from_axes (fun _=>C.flip v) (fun _=>D.flip v) (P x)
        (fun i=>congrArg (fun T:V4→L[ℝ]ℝ=>T v) (row i))
    exact congrArg (fun T:V4→L[ℝ]ℝ=>T u) line
  change sectionExteriorAt B x (eAxis i) (eAxis j)=_
  rw [q,norm_section_exterior_const_scale _ x _ _ _ dA,sectionExteriorOne_pull P A x _ _ p r]
  rw [Matrix.smul_apply,smul_eq_mul,show J=fluxTransferMatrix (fderiv ℝ P x) by rfl,fluxTransferMatrix_pair,orig]

theorem norm_actual_phase_Hodge_linearity_constant (G F:FourMatrix) (c:ℝ) (i j:Ix4) :
    physicalPointDual G (c • F) 1 i j=c*physicalPointDual G F 1 i j := by
  rw [norm_actual_hodge_same_input_two_form_linear_coefficients,
    norm_actual_hodge_same_input_two_form_linear_coefficients]
  simp only [Matrix.smul_apply,smul_eq_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

end
end EMClassification
#print axioms EMClassification.norm_actual_native_KillingTwo_is_longitudinal_exterior
#print axioms EMClassification.norm_actual_native_KillingTwo_under_time_rescale
#print axioms EMClassification.norm_actual_phase_Hodge_linearity_constant
