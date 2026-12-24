import TOD2_NORM_ACTUAL_TAIL_KILLING_TWO_MATRIX_R8
import TOD2_NORM_ACTUAL_PRODUCT_MAXWELL_CLOSED_R9

/-! Same product Hodge orientation for F and the genuine
d(gT). The contraction λ=ι_T⋆d(gT) satisfies the actual
Einstein–Maxwell identity on the original product, not just
in unrelated local charts. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold Topology ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 2700000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

def normRealTailTwist : SectionCovector V4 :=
  fun y=>chartB (writtenFixedHodge (H.normRealTailWrittenTensor H.g)
    H.normRealTailKillingTwo 1) y (eAxis 0)

theorem norm_actual_product_same_Maxwell_twist :
    ∃R≥H.R,∀z:V4,R<‖(normOriginalTailFrame.symm z).2‖→
      DifferentiableAt ℝ H.normRealTailTwist z ∧
      ∀u v,sectionExteriorAt H.normRealTailTwist z u v=
        4*(H.normRealTailElectricContraction z u*H.normRealTailMagneticContraction z v-
           H.normRealTailElectricContraction z v*H.normRealTailMagneticContraction z u) := by
  obtain ⟨R,r,F⟩ := H.tailSpatial_floor
  refine ⟨R,r,fun z hz=>?_⟩
  let p := H.tailSweep (normOriginalTailFrame.symm z)
  let P := H.normRealTailChart p
  let g := coordTensor H.g p
  let g' : Cov2 := H.normRealTailWrittenTensor H.g
  let V := writtenGenerator H.flow p
  let b := coordTensor H.F p
  let b' := H.normRealTailWrittenTensor H.F
  let k := writtenKillingTwo g V
  let k' := H.normRealTailKillingTwo
  let J := fun y=>fluxTransferMatrix (fderiv ℝ P y)
  let s := if 0<(J z).det then (1:ℝ) else -1
  let w₀ := fun y=>chartB (writtenFixedHodge g k s) y (V y)
  let a₀ := fun y=>chartB b y (V y)
  let b₀ := fun y=>chartB (writtenFixedHodge g b s) y (V y)
  have hp : H.tailSweep (normOriginalTailFrame.symm z)∈(extChartAt STModel p).source :=
    mem_extChartAt_source p
  have ht : P z∈(extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  have P₂ : ContDiffAt ℝ 2 P z := (H.norm_real_tailChart_CTop p z (r.trans_lt hz) hp).of_le (by simp)
  have DJ := norm_tail_jacobian_det_continuousAt P z P₂
  have nJ : (J z).det≠0 := H.norm_real_tailChart_matrix_nonsingular p z (r.trans_lt hz) (F _ hz) hp
  have signEq := norm_chart_hodge_sign_constant_of_determinant_germ (fun y=>(J y).det) z DJ nJ
  have domain := H.norm_actual_tail_chart_source_germ p z R r hz hp
  have signs : s=1∨s= -1 := by by_cases c : 0<(J z).det <;> simp [s,c]
  have all : ∀ᶠ y in 𝓝 z,H.normRealTailTwist y=sectionPullOne P w₀ y ∧
      H.normRealTailElectricContraction y=sectionPullOne P a₀ y ∧
      H.normRealTailMagneticContraction y=sectionPullOne P b₀ y := by
    filter_upwards [domain,signEq] with y hy sy
    have htY : P y∈(extChartAt STModel p).target := (extChartAt STModel p).map_source hy.2
    have hx := r.trans_lt hy.1
    have gP : g' y=(J y).transpose*g (P y)*J y :=
      H.norm_real_tailChart_matrix_pull H.g H.metric_stationary p y hx hy.2
    have bP : b' y=(J y).transpose*b (P y)*J y :=
      H.norm_real_tailChart_matrix_pull H.F H.field_stationary p y hx hy.2
    have kP : k' y=(J y).transpose*k (P y)*J y :=
      H.norm_real_tail_KillingTwo_actual_matrix_pull p y hx hy.2
    have gen : fderiv ℝ P y (eAxis 0)=V (P y) := H.norm_real_tailChart_generator_exact p y hx hy.2
    have J0 : (J y).det≠0 := H.norm_real_tailChart_matrix_nonsingular p y hx (F _ hy.1) hy.2
    have dual (d d' : Cov2) (hd : d' y=(J y).transpose*d (P y)*J y) :
        writtenFixedHodge g' d' 1 y=(J y).transpose*writtenFixedHodge g d s (P y)*J y := by
      have q := (norm_chart_hodge_signed_actual_matrix_germ (g (P y)) (g' y) (d (P y))
        (d' y) (J y) (actualWritten_lorentz_det_negative H.g H.lorentz p htY) J0 gP hd).2.2
      change (if 0<(J y).det then (1:ℝ) else -1)=s at sy
      rw [sy] at q
      calc
        writtenFixedHodge g' d' 1 y=physicalPointDual (g' y) (d' y) 1 :=
          writtenFixedHodge_eq_physical g' d' 1 y
        _=(J y).transpose*physicalPointDual (g (P y)) (d (P y)) s*J y := q
        _=_ := by rw [writtenFixedHodge_eq_physical g d s (P y)]
    exact ⟨norm_chart_time_contraction_from_actual_matrix P V _ _ y gen (dual k k' kP),
      norm_chart_time_contraction_from_actual_matrix P V b' b y gen bP,
      norm_chart_time_contraction_from_actual_matrix P V _ _ y gen (dual b b' bP)⟩
  let w := normCoordSectionForm (contractTwo (fun y i=>V y i) (writtenFixedHodge g k s))
  let a := normCoordSectionForm (contractTwo (fun y i=>V y i) b)
  let b₁ := normCoordSectionForm (contractTwo (fun y i=>V y i) (writtenFixedHodge g b s))
  have ew : w=w₀ := funext (fun y=>norm_contractTwo_true_chartB_form V _ y)
  have ea : a=a₀ := funext (fun y=>norm_contractTwo_true_chartB_form V _ y)
  have eb : b₁=b₀ := funext (fun y=>norm_contractTwo_true_chartB_form V _ y)
  have orig := H.norm_actual_fixed_sign_twist_as_section_forms p (P z) ht s signs
  change DifferentiableAt ℝ w (P z) ∧
    ∀u v,sectionExteriorAt w (P z) u v=4*(a (P z) u*b₁ (P z) v-a (P z) v*b₁ (P z) u) at orig
  rw [ew,ea,eb] at orig
  have dw := P₂.differentiableAt (by decide)
  have dj := (P₂.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have nearTwist : H.normRealTailTwist=ᶠ[𝓝 z] sectionPullOne P w₀ := all.mono (fun _ h=>h.1)
  have val := all.self_of_nhds
  refine ⟨((orig.1.comp z dw).clm_comp dj).congr_of_eventuallyEq nearTwist,fun u v=>?_⟩
  rw [val.2.1,val.2.2]
  have curl : sectionExteriorAt H.normRealTailTwist z u v=
      sectionExteriorAt (sectionPullOne P w₀) z u v := by
    unfold sectionExteriorAt
    rw [nearTwist.fderiv_eq]
  rw [curl,sectionExteriorOne_pull P w₀ z u v P₂ orig.1,orig.2]
  rfl

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_product_same_Maxwell_twist

