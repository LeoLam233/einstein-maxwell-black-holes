import TOD2_CORNER_GNC_ACTUAL_SAME_AXIS_TRANSVERSE_VELOCITY_READ_R2
import TOD2_CORNER_GNC_ACTUAL_COMMON_AXIS_RESCALE_DERIVATIVE_R2
import TOD2_CORNER_GNC_ACTUAL_CLOSED_SIDE_METRIC_EXACT_R2
import RAY_ACTUAL_PHASE_JET_R2

/-! The equality of the two true physical transverse initial phases
is produced by their shared actual affine face and the original
metric, not imposed as an overlap premise. -/
namespace EMClassification.WedgeEdge
open Set Filter Function ClassificationInput
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (Fin 2→ℝ)

def gncActualOldScreenVector (z:Y) : E :=
  z 0 • eAxis 2+z 1 • eAxis 3

theorem gnc_actual_completed_B_slot_pairs_only_actual_A_axis
    (κ P:ℝ) (f:E→ℝ) (h:Fin 2→E→ℝ) (γ:Fin 2→Fin 2→E→ℝ)
    (x v:E) :
    chartB (gncActualCompletedMetricMatrix κ P f h γ) x (eAxis 1) v=axisRead 0 v/2 := by
  rw [chartB_eval]
  simp [Fin.sum_univ_four,eAxis,axisRead,
    fun j=>(gnc_actual_corner_metric_B_row_is_constant κ P f h γ x j).1]
  ring

theorem gnc_actual_rescaled_axis_and_true_screen_differential
    (c:E→ℝ) (x:E) (c0:c x≠0) (dc:Y→L[ℝ]ℝ)
    (D₀:fderiv ℝ c x (eAxis 0)=0)
    (Dₛ:∀z,fderiv ℝ c x (gncActualOldScreenVector z)=dc z) :
    gncActualRescaledCutDerivative c x (eAxis 0)=
      gncActualCornerWriteVelocity (gncCommonAxisScaledGenerator (c x)) ∧
    ∀z,gncActualRescaledCutDerivative c x (gncActualOldScreenVector z)=
      gncActualCornerWriteVelocity (gncCommonAxisScaleTangent (axisRead 0 x/c x) (c x) dc z) := by
  have one : c x/(c x)^2=1/c x := by field_simp [c0]
  constructor
  · unfold gncActualRescaledCutDerivative
    rw [D₀]
    simp [gncActualCornerWriteVelocity,gncCommonAxisScaledGenerator,eAxis,axisRead,one]
  · intro z
    have alg : -(axisRead 0 x*dc z)/(c x)^2=
        -(axisRead 0 x/c x)*dc z/c x := by field_simp [c0]
    simp only [gncActualRescaledCutDerivative,Dₛ]
    have s (i:Ix4) : axisRead i (gncActualOldScreenVector z)=
        z 0*(eAxis 2) i+z 1*(eAxis 3) i := by
      simp [gncActualOldScreenVector,axisRead]
    rw [s 0,s 2,s 3]
    simpa [gncActualCornerWriteVelocity,gncCommonAxisScaleTangent,eAxis] using
      congrArg (fun a:ℝ=>a • eAxis 0+z 0 • eAxis 2+z 1 • eAxis 3) alg

theorem gnc_actual_original_axis_germ_produces_exact_corrected_transverse_launch
    (κ P κ' P':ℝ) (f f':E→ℝ) (h h':Fin 2→E→ℝ) (γ γ':Fin 2→Fin 2→E→ℝ)
    (c:E→ℝ) (d:Fin 2→E→ℝ) (g:Fin 2→Fin 2→E→ℝ)
    (x:E) (B0:axisRead 1 x=0) (C:0<c x) (cD:DifferentiableAt ℝ c x)
    (dc:Y→L[ℝ]ℝ) (D₀:fderiv ℝ c x (eAxis 0)=0)
    (Dₛ:∀z,fderiv ℝ c x (gncActualOldScreenVector z)=dc z)
    (grad:∀z,gncActualAxisAngularBilinear (fun i j=>g i j x) (fun i=>d i x) z=dc z)
    (pos:∀z:Y,z≠0→0<gncActualAxisAngularBilinear (fun i j=>g i j x) z z)
    (old new:E→E) (F:Cov2) :
    let y:=gncActualVertexTransitionBase (fun z=>(c z)⁻¹) x
    (∀i j,g i j x=gncActualCompletedCornerCoefficient κ P (γ i j) y) →
    DifferentiableAt ℝ old y → DifferentiableAt ℝ new x →
    (∀ᶠ z in 𝓝 x,axisRead 1 z=0→
      new z=old (gncActualVertexTransitionBase (fun u=>(c u)⁻¹) z)) →
    Surjective (fderiv ℝ old y) →
    (∀u v,immersionMetric F old y u v=chartB (gncActualCompletedMetricMatrix κ P f h γ) y u v) →
    (∀u v,immersionMetric F new x u v=chartB (gncActualCompletedMetricMatrix κ' P' f' h' γ') x u v) →
      ∀ B:ℝ,stateMap old (y,B • gncActualVertexTransitionW c d g x)=stateMap new (x,B • eAxis 1) := by
  intro y γsame oldD newD shared surj oldG newG
  let G:=gncActualCompletedMetricMatrix κ P f h γ
  let G':=gncActualCompletedMetricMatrix κ' P' f' h' γ'
  let J:=fderiv ℝ old y
  let J':=fderiv ℝ new x
  have y0 : axisRead 1 y=0 := by simp [y,gncActualVertexTransitionBase,eAxis,axisRead]
  have ⟨Dgen,Dcuts⟩:=gnc_actual_rescaled_axis_and_true_screen_differential c x C.ne' dc D₀ Dₛ
  have S (v:E) (v0:axisRead 1 v=0) :
      new x=old y ∧ J' v=J (gncActualRescaledCutDerivative c x v) :=
    gnc_actual_true_shared_axis_germ_pays_physical_tangent_chain c old new x v C.ne' cD B0 v0 oldD newD shared
  have ⟨pEq,gEq⟩:=S (eAxis 0) (by simp [eAxis,axisRead])
  rw [Dgen] at gEq
  have cEq (z:Y) : J' (gncActualOldScreenVector z)=J
      (gncActualCornerWriteVelocity (gncCommonAxisScaleTangent (axisRead 0 x/c x) (c x) dc z)) := by
    have Q : axisRead 1 (gncActualOldScreenVector z)=0 := by simp [gncActualOldScreenVector,eAxis,axisRead]
    exact (S _ Q).2.trans (congrArg J (Dcuts z))
  obtain ⟨W,WJ⟩:=surj (J' (eAxis 1))
  have O (u v:E) : chartB G y u v=chartB F (old y) (J u) (J v) := (oldG u v).symm
  have N (u v:E) : chartB F (new x) (J' u) (J' v)=chartB G' x u v := newG u v
  have cross : chartB G y W (gncActualCornerWriteVelocity (gncCommonAxisScaledGenerator (c x)))=1/2 := by
    rw [O,WJ,←gEq,←pEq,N]
    simpa [G',eAxis,axisRead] using gnc_actual_completed_B_slot_pairs_only_actual_A_axis κ' P' f' h' γ' x (eAxis 0)
  have ortho (z:Y) : chartB G y W
      (gncActualCornerWriteVelocity (gncCommonAxisScaleTangent (axisRead 0 x/c x) (c x) dc z))=0 := by
    rw [O,WJ,←cEq z,←pEq,N]
    simpa [G',gncActualOldScreenVector,eAxis,axisRead] using
      gnc_actual_completed_B_slot_pairs_only_actual_A_axis κ' P' f' h' γ' x (gncActualOldScreenVector z)
  have nul : chartB G y W W=0 := by
    rw [O,WJ,←pEq,N]
    simpa [G',eAxis,axisRead] using gnc_actual_completed_B_slot_pairs_only_actual_A_axis κ' P' f' h' γ' x (eAxis 1)
  have U := gnc_actual_completed_axis_W_is_specific_true_null_transverse κ P f h γ c d g y x
    y0 C γsame dc grad pos W cross ortho nul
  intro B
  apply Prod.ext
  · exact pEq.symm
  · change J (B • gncActualVertexTransitionW c d g x)=J' (B • eAxis 1)
    rw [←U,map_smul,map_smul,WJ]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_completed_B_slot_pairs_only_actual_A_axis
#print axioms EMClassification.WedgeEdge.gnc_actual_rescaled_axis_and_true_screen_differential
#print axioms EMClassification.WedgeEdge.gnc_actual_original_axis_germ_produces_exact_corrected_transverse_launch
