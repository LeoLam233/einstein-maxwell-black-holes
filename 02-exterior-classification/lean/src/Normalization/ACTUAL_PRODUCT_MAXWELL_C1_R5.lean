import TOD2_NORM_ACTUAL_PRODUCT_MAXWELL_CLOSED_R9
import TOD2_NORM_ACTUAL_CHART_MAXWELL_C1_CONTRACTIONS_R5

/-! Read the two genuine product-form germs in a fixed
regular ambient chart, including the exact Maxwell dual
orientation. The C¹ map is used to derive a C² primitive. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold Topology ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4540
set_option maxHeartbeats 4080000
local notation "V4" => SpaceTimeModel
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem norm_actual_product_Maxwell_contractions_C1 :
    ∃R≥H.R,∀z:V4,R<‖(normOriginalTailFrame.symm z).2‖→
      ContDiffAt ℝ 1 H.normRealTailElectricContraction z ∧
      ContDiffAt ℝ 1 H.normRealTailMagneticContraction z := by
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
  obtain ⟨e,d⟩ := H.norm_real_fixed_original_Maxwell_forms_C1 p (P z) ht s
  have LP : ContDiffAt ℝ 1 (fderiv ℝ P) z := reg.fderiv_right (m:=1) (by decide)
  have RP : ContDiffAt ℝ 1 P z := reg.of_le (by decide)
  have a : A=ᶠ[𝓝 z] sectionPullOne P E₀ := forms.mono (fun _ h=>h.1)
  have c : C=ᶠ[𝓝 z] sectionPullOne P D₀ := forms.mono (fun _ h=>h.2)
  have dA : ContDiffAt ℝ 1 (sectionPullOne P E₀) z := (e.comp z RP).clm_comp LP
  have dC : ContDiffAt ℝ 1 (sectionPullOne P D₀) z := (d.comp z RP).clm_comp LP
  exact ⟨dA.congr_of_eventuallyEq a,dC.congr_of_eventuallyEq c⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_product_Maxwell_contractions_C1
