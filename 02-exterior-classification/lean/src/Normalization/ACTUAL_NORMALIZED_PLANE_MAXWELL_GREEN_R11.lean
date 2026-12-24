import TOD2_NORM_ACTUAL_NORMALIZED_MAXWELL_AND_TWIST_FIELD_R7
import TOD2_NORM_ACTUAL_WHOLE_PLANE_PHYSICAL_POTENTIAL_C2_R7
import TOD2_NORM_ACTUAL_PHASE_COMPLEX_MAXWELL_RESCALE

/-! On a genuine transverse graph, the same Maxwell
potential and true normalized twist satisfy the original
Green identity with the fixed physical orientation. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold Topology ContDiff Matrix BigOperators ComplexConjugate
noncomputable section
set_option maxRecDepth 4910
set_option maxHeartbeats 4800000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel
local notation "X" => NormPlane

theorem norm_sectionPullOne_fixed_linear_comp
    {U V W:Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (P:U→V) (L:V→L[ℝ]W) (A:SectionCovector W) (x:U)
    (h:DifferentiableAt ℝ P x) :
    sectionPullOne P (sectionPullOne L A) x=sectionPullOne (L ∘ P) A x := by
  have j : fderiv ℝ (L ∘ P) x=L.comp (fderiv ℝ P x) :=
    (L.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  unfold sectionPullOne
  have w : fderiv ℝ (fun v=>L v) (P x)=L := L.hasFDerivAt.fderiv
  rw [j,w]
  rfl

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace V4 M] [ChartedSpace E S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_normalized_true_plane_Maxwell_twist_and_C2
    (H:ClassificationInput (M:=M) (S:=S)) (a:ℝ) (an:0<a)
    (Q:E→L[ℝ]E) (qI:Function.Involutive Q) (qN:∀x:E,‖Q x‖=‖x‖) :
    let L := normNullPhaseNativeSpacetimeLinear a Q
    let J := fluxTransferMatrix L
    let g : Cov2 := fun z=>
      let y := (normOriginalTailFrame.symm z).2
      normOriginalStationaryMetricBlock (H.normActualNormalizedNullLapse a Q y)
        (H.normActualNormalizedNullShift a Q y) (H.normActualNormalizedSpatialMetric Q y)
    let F : Cov2 := fun z=>Jᵀ*(show FourMatrix from H.normRealTailWrittenTensor H.F (L z))*J
    ∃R≥H.R,∀Z:ℝ,0<Z→R<Z/2→∀v:X→ℝ,ContDiff ℝ 2 v→
      (∀x,|v x|≤normTransverseRadius Z x/4)→
      ∃φ:X→ℂ,
        let P := fun x=>normOriginalNullCollarChartC2 (ContinuousLinearMap.id ℝ E) Z v (0,x)
        let A := sectionPullOne P (fun y=>chartB F y (eAxis 0))
        let B := sectionPullOne P (fun y=>chartB (writtenFixedHodge g F 1) y (eAxis 0))
        let W := sectionPullOne P (normNativeSourceTwist g 1)
        ContDiff ℝ 2 φ ∧ Differentiable ℝ W ∧
        (∀x u,fderiv ℝ φ x u=(A x u:ℂ)+Complex.I*(B x u:ℂ)) ∧
        ∀x u v,sectionExteriorAt W x u v=4*(star (fderiv ℝ φ x u)*fderiv ℝ φ x v).im := by
  intro L J g F
  obtain ⟨s,hs,_,R₁,r₁,fields⟩ := H.norm_actual_normalized_phase_same_Maxwell_and_twist a an Q qI qN
  obtain ⟨R₂,_,G⟩ := H.norm_actual_entire_plane_C2_source_same_physical_field
  let R := max R₁ R₂
  refine ⟨R,r₁.trans (le_max_left _ _),fun Z z0 rz v vC va=>?_⟩
  let P := fun x=>normOriginalNullCollarChartC2 (ContinuousLinearMap.id ℝ E) Z v (0,x)
  let P₀ := fun x=>normOriginalNullCollarChartC2 Q Z v (0,x)
  let A₀ := sectionPullOne P₀ H.normRealTailElectricContraction
  let B₀ := sectionPullOne P₀ H.normRealTailMagneticContraction
  let W₀ := sectionPullOne P₀ H.normRealTailTwist
  have eq : L ∘ P=P₀ := by
    funext x
    unfold L normNullPhaseNativeSpacetimeLinear
    change normOriginalTailFrame (normNullPhaseLinearProduct a Q (normOriginalTailFrame.symm (P x)))=P₀ x
    have r : normOriginalTailFrame.symm (P x)=(0,normPhysicalTransverseCollarPoint Z v (0,x)) :=
      normOriginalTailFrame.symm_apply_apply _
    rw [r]
    change normOriginalTailFrame (a⁻¹*0,Q (normPhysicalTransverseCollarPoint Z v (0,x)))=P₀ x
    rw [mul_zero]
    rfl
  have b₁ : R₁<Z/2 := (le_max_left _ _).trans_lt rz
  have b₂ : R₂<Z/2 := (le_max_right _ _).trans_lt rz
  have far (x:X) : R₁<‖(normOriginalTailFrame.symm (P x)).2‖ := by
    have r : normOriginalTailFrame.symm (P x)=(0,normPhysicalTransverseCollarPoint Z v (0,x)) :=
      normOriginalTailFrame.symm_apply_apply _
    have h : (0,x)∈normOriginalTransverseUnitCollar (1/4) := by
      change (0:ℝ)∈Ioo (-(1/4)) (1/4)
      norm_num
    rw [r]
    exact b₁.trans_le (norm_physical_normalized_collar_stays_far Z z0 v (0,x) va h).1
  have dP (x:X) : DifferentiableAt ℝ P x := by
    let N : X→L[ℝ]NormTransverseCylinder := ContinuousLinearMap.inr ℝ ℝ X
    have r := (norm_physical_transverse_collar_point_C2 Z z0 v (N x) vC.contDiffAt).differentiableAt (by decide)
    exact normOriginalTailFrame.toContinuousLinearMap.differentiableAt.comp x
      ((differentiableAt_const (0:ℝ)).prodMk (r.comp x N.differentiableAt))
  obtain ⟨φ₀,regφ,regW,dφ,dW⟩ := G Q qN Z z0 b₂ v vC va
  let A := sectionPullOne P (fun y=>chartB F y (eAxis 0))
  let B := sectionPullOne P (fun y=>chartB (writtenFixedHodge g F 1) y (eAxis 0))
  let W := sectionPullOne P (normNativeSourceTwist g 1)
  have AA (x:X) : A x=a⁻¹ • A₀ x := by
    have h := (fields (P x) (far x)).1
    change (chartB F (P x) (eAxis 0)).comp (fderiv ℝ P x)=_
    rw [h,ContinuousLinearMap.smul_comp]
    change _ • sectionPullOne P (sectionPullOne L _) x=_
    rw [norm_sectionPullOne_fixed_linear_comp P L _ x (dP x),eq]
  have BB (x:X) : B x=(s*a⁻¹) • B₀ x := by
    have h := (fields (P x) (far x)).2.1
    change (chartB (writtenFixedHodge g F 1) (P x) (eAxis 0)).comp (fderiv ℝ P x)=_
    rw [h,ContinuousLinearMap.smul_comp]
    change _ • sectionPullOne P (sectionPullOne L _) x=_
    rw [norm_sectionPullOne_fixed_linear_comp P L _ x (dP x),eq]
  have WW : W=(fun x=>(s*(a⁻¹)^2) • W₀ x) := by
    funext x
    have h := (fields (P x) (far x)).2.2.1
    change (normNativeSourceTwist g 1 (P x)).comp (fderiv ℝ P x)=_
    rw [h,ContinuousLinearMap.smul_comp]
    change _ • sectionPullOne P (sectionPullOne L _) x=_
    rw [norm_sectionPullOne_fixed_linear_comp P L _ x (dP x),eq]
  let φ := normActualPhaseMaxwellScalar a s ∘ φ₀
  have dφₙ (x:X) := norm_actual_phase_Maxwell_potential_and_same_Green_scale a s φ₀ x
    (fun u=>A₀ x u) (fun u=>B₀ x u) (regφ.differentiable (by decide) x) (dφ x)
  refine ⟨φ,(normActualPhaseMaxwellScalar a s).contDiff.comp regφ,?_,?_,?_⟩
  · change Differentiable ℝ W
    rw [WW]
    exact regW.const_smul (s*(a⁻¹)^2)
  · intro x u
    change fderiv ℝ φ x u=(A x u:ℂ)+Complex.I*(B x u:ℂ)
    rw [AA,BB]
    exact (dφₙ x).2.1 u
  · intro x u v
    change sectionExteriorAt W x u v=_
    have w := (dφₙ x).2.2 u v
    change (star (fderiv ℝ φ x u)*fderiv ℝ φ x v).im=
      (s*(a⁻¹)^2)*(star (fderiv ℝ φ₀ x u)*fderiv ℝ φ₀ x v).im at w
    rw [WW,norm_section_exterior_const_scale _ x u v _ (regW x),dW,w]
    ring

end
end EMClassification
#print axioms EMClassification.norm_sectionPullOne_fixed_linear_comp
#print axioms EMClassification.ClassificationInput.norm_actual_normalized_true_plane_Maxwell_twist_and_C2
