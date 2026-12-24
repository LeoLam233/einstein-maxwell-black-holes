import TOD2_NORM_ACTUAL_TAIL_CHART_ORIENTATION_GERM_R5
import TOD2_NORM_ACTUAL_FLOWBOX_CONTRACTION_TRANSPORT_R7
import TOD2_NORM_ACTUAL_COLLAR_PULLED_MAXWELL_CLOSED

/-! The two true Maxwell one-forms on the actual far product.
Local ambient charts prove the real equations, while the
product fixes the sign in overlap without invoking any later
DOC or global orientation theorem. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold Topology ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 2600000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

def normRealTailElectricContraction : SectionCovector V4 :=
  fun y=>chartB (H.normRealTailWrittenTensor H.F) y (eAxis 0)

def normRealTailMagneticContraction : SectionCovector V4 :=
  fun y=>chartB (writtenFixedHodge (H.normRealTailWrittenTensor H.g)
                  (H.normRealTailWrittenTensor H.F) 1) y (eAxis 0)

theorem norm_actual_product_Maxwell_contractions_closed :
    ∃R≥H.R,∀z:V4,R<‖(normOriginalTailFrame.symm z).2‖→
      (DifferentiableAt ℝ H.normRealTailElectricContraction z ∧
       DifferentiableAt ℝ H.normRealTailMagneticContraction z) ∧
      (∀u v,sectionExteriorAt H.normRealTailElectricContraction z u v=0) ∧
      ∀u v,sectionExteriorAt H.normRealTailMagneticContraction z u v=0 := by
  obtain ⟨R,hR,F⟩ := H.tailSpatial_floor
  refine ⟨R,hR,fun z hz=>?_⟩
  let p := H.tailSweep (normOriginalTailFrame.symm z)
  let P := H.normRealTailChart p
  let g := coordTensor H.g p
  let B := coordTensor H.F p
  let g' : Cov2 := H.normRealTailWrittenTensor H.g
  let B' : Cov2 := H.normRealTailWrittenTensor H.F
  let V := writtenGenerator H.flow p
  let A := H.normRealTailElectricContraction
  let C := H.normRealTailMagneticContraction
  let J := fun y=>fluxTransferMatrix (fderiv ℝ P y)
  let s := if 0<(J z).det then (1:ℝ) else -1
  have hp : H.tailSweep (normOriginalTailFrame.symm z)∈(extChartAt STModel p).source :=
    mem_extChartAt_source p
  have ht : P z∈(extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  have reg : ContDiffAt ℝ 2 P z := (H.norm_real_tailChart_CTop p z (hR.trans_lt hz) hp).of_le (by simp)
  have DJ := norm_tail_jacobian_det_continuousAt P z reg
  have nJ : (J z).det≠0 :=
    H.norm_real_tailChart_matrix_nonsingular p z (hR.trans_lt hz) (F _ hz) hp
  have signEq := norm_chart_hodge_sign_constant_of_determinant_germ (fun y=>(J y).det) z DJ nJ
  have domain := H.norm_actual_tail_chart_source_germ p z R hR hz hp
  have signs : s=1∨s= -1 := by by_cases c : 0<(J z).det <;> simp [s,c]
  let E₀ : SectionCovector V4 := fun y=>chartB B y (V y)
  let D₀ : SectionCovector V4 := fun y=>chartB (writtenFixedHodge g B s) y (V y)
  have forms : ∀ᶠ y in 𝓝 z,A y=sectionPullOne P E₀ y ∧ C y=sectionPullOne P D₀ y := by
    filter_upwards [domain,signEq] with y hy sy
    have target : P y∈(extChartAt STModel p).target := (extChartAt STModel p).map_source hy.2
    have hx := hR.trans_lt hy.1
    have gCov : g' y=(J y).transpose*g (P y)*J y :=
      H.norm_real_tailChart_matrix_pull H.g H.metric_stationary p y hx hy.2
    have fCov : B' y=(J y).transpose*B (P y)*J y :=
      H.norm_real_tailChart_matrix_pull H.F H.field_stationary p y hx hy.2
    have gen : fderiv ℝ P y (eAxis 0)=V (P y) :=
      H.norm_real_tailChart_generator_exact p y hx hy.2
    have nondeg : (J y).det≠0 :=
      H.norm_real_tailChart_matrix_nonsingular p y hx (F _ hy.1) hy.2
    have loc := norm_chart_hodge_signed_actual_matrix_germ (g (P y)) (g' y) (B (P y))
      (B' y) (J y) (actualWritten_lorentz_det_negative H.g H.lorentz p target) nondeg gCov fCov
    have dual : writtenFixedHodge g' B' 1 y=(J y).transpose*writtenFixedHodge g B s (P y)*J y := by
      have dp := loc.2.2
      change (if 0<(J y).det then (1:ℝ) else -1)=s at sy
      rw [sy] at dp
      calc
        writtenFixedHodge g' B' 1 y=physicalPointDual (g' y) (B' y) 1 :=
          writtenFixedHodge_eq_physical g' B' 1 y
        _=(J y).transpose*physicalPointDual (g (P y)) (B (P y)) s*J y := dp
        _=_ := by rw [writtenFixedHodge_eq_physical g B s (P y)]
    exact ⟨norm_chart_time_contraction_from_actual_matrix P V B' B y gen fCov,
      norm_chart_time_contraction_from_actual_matrix P V _ _ y gen dual⟩
  have I := H.norm_real_fixed_original_Maxwell_forms_closed p (P z) ht s signs
  obtain ⟨⟨e,d⟩,hE,hD⟩ := I
  have dP := (reg.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have rP := reg.differentiableAt (by decide)
  have a : A=ᶠ[𝓝 z] sectionPullOne P E₀ := forms.mono (fun _ h=>h.1)
  have c : C=ᶠ[𝓝 z] sectionPullOne P D₀ := forms.mono (fun _ h=>h.2)
  have dA : DifferentiableAt ℝ (sectionPullOne P E₀) z := (e.comp z rP).clm_comp dP
  have dC : DifferentiableAt ℝ (sectionPullOne P D₀) z := (d.comp z rP).clm_comp dP
  refine ⟨⟨dA.congr_of_eventuallyEq a,dC.congr_of_eventuallyEq c⟩,fun u v=>?_,fun u v=>?_⟩
  · change sectionExteriorAt A z u v=0
    unfold sectionExteriorAt
    rw [a.fderiv_eq]
    exact (sectionExteriorOne_pull P E₀ z u v reg e).trans (hE _ _)
  · change sectionExteriorAt C z u v=0
    unfold sectionExteriorAt
    rw [c.fderiv_eq]
    exact (sectionExteriorOne_pull P D₀ z u v reg d).trans (hD _ _)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_product_Maxwell_contractions_closed

