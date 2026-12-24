import TOD2_NORM_ACTUAL_NORMALIZED_MAXWELL_AND_TWIST_FIELD_R7
import TOD2_NORM_ACTUAL_WHOLE_PLANE_PHYSICAL_POTENTIAL_C2_R7

/-! The Maxwell source in the original twist identity
survives all native directions of the fixed normalized
chart. This matters for the w-horizontal identity, not
only for the Green integral on w=0. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold Topology ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4820
set_option maxHeartbeats 4540000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace V4 M] [ChartedSpace E S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_normalized_twist_Maxwell_all_slots
    (H:ClassificationInput (M:=M) (S:=S)) (a:ℝ) (a0:0<a)
    (Q:E→L[ℝ]E) (qI:Function.Involutive Q) (qN:∀x:E,‖Q x‖=‖x‖) :
    let L := normNullPhaseNativeSpacetimeLinear a Q
    let J := fluxTransferMatrix L
    let g : Cov2 := fun z=>
      let y := (normOriginalTailFrame.symm z).2
      normOriginalStationaryMetricBlock (H.normActualNormalizedNullLapse a Q y)
        (H.normActualNormalizedNullShift a Q y) (H.normActualNormalizedSpatialMetric Q y)
    let F : Cov2 := fun z=>Jᵀ*(show FourMatrix from H.normRealTailWrittenTensor H.F (L z))*J
    let A := fun z=>chartB F z (eAxis 0)
    let B := fun z=>chartB (writtenFixedHodge g F 1) z (eAxis 0)
    let W := normNativeSourceTwist g 1
    ∃R≥H.R,∀z:V4,R<‖(normOriginalTailFrame.symm z).2‖→
      DifferentiableAt ℝ W z ∧ ∀u v,sectionExteriorAt W z u v=
         4*(A z u*B z v-A z v*B z u) := by
  intro L J g F A B W
  obtain ⟨s,_,_,R₀,r₀,field⟩ := H.norm_actual_normalized_phase_same_Maxwell_and_twist a a0 Q qI qN
  obtain ⟨R₁,r₁,old⟩ := H.norm_actual_product_same_Maxwell_twist
  let R := max R₀ R₁
  refine ⟨R,r₀.trans (le_max_left _ _),fun z hz=>?_⟩
  have far₀ : R₀<‖(normOriginalTailFrame.symm z).2‖ := (le_max_left _ _).trans_lt hz
  have radius (z:V4) : ‖(normOriginalTailFrame.symm (L z)).2‖=‖(normOriginalTailFrame.symm z).2‖ := by
    rw [norm_NullPhaseNative_ordinary_parts]
    exact qN _
  have far₁ : R₁<‖(normOriginalTailFrame.symm (L z)).2‖ := by
    rw [radius]
    exact (le_max_right _ _).trans_lt hz
  let W₀ := sectionPullOne L H.normRealTailTwist
  let A₀ := sectionPullOne L H.normRealTailElectricContraction
  let B₀ := sectionPullOne L H.normRealTailMagneticContraction
  let c := s*(a⁻¹)^2
  have fder (y:V4) : fderiv ℝ (fun x=>L x) y=L := L.hasFDerivAt.fderiv
  have eqW : W=ᶠ[𝓝 z] (fun y=>c • W₀ y) := by
    have openR : Continuous (fun y:V4=>‖(normOriginalTailFrame.symm y).2‖) :=
      (continuous_snd.comp normOriginalTailFrame.symm.continuous).norm
    have e : ∀ᶠ y in 𝓝 z,R₀<‖(normOriginalTailFrame.symm y).2‖ := openR.continuousAt.preimage_mem_nhds (Ioi_mem_nhds far₀)
    exact e.mono (fun y h=>(field y h).2.2.1)
  have dw := (old (L z) far₁).1
  have pullDiff : DifferentiableAt ℝ W₀ z := by
    have e : W₀=fun y=>(H.normRealTailTwist (L y)).comp L := by
      funext y
      unfold W₀ sectionPullOne
      rw [fder]
    rw [e]
    exact (dw.comp z L.differentiableAt).clm_comp (differentiableAt_const _)
  refine ⟨(pullDiff.const_smul c).congr_of_eventuallyEq eqW,fun u v=>?_⟩
  have ee := (field z far₀).1
  have bb := (field z far₀).2.1
  have natural := sectionExteriorOne_pull L H.normRealTailTwist z u v L.contDiff.contDiffAt dw
  have Wgerm : sectionExteriorAt W z u v=sectionExteriorAt (fun y=>c • W₀ y) z u v := by
    unfold sectionExteriorAt
    rw [eqW.fderiv_eq]
  rw [Wgerm,norm_section_exterior_const_scale W₀ z u v c pullDiff]
  change c*sectionExteriorAt (sectionPullOne L H.normRealTailTwist) z u v=_
  rw [natural,(old (L z) far₁).2]
  unfold A B
  rw [ee,bb]
  have Ld : fderiv ℝ (fun y:V4=>normNullPhaseNativeSpacetimeLinear a Q y) z=L := L.hasFDerivAt.fderiv
  simp only [sectionPullOne,_root_.smul_apply,smul_eq_mul,Ld,ContinuousLinearMap.comp_apply]
  simp only [fder]
  unfold c L
  ring

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_normalized_twist_Maxwell_all_slots
