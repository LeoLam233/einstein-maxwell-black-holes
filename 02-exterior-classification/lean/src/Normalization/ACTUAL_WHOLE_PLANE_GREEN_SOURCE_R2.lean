import TOD2_NORM_ACTUAL_TAIL_TWIST_GERM_TRANSPORT_R9
import TOD2_NORM_ACTUAL_NULL_COLLAR_POTENTIAL_C2
import TOD2_NORM_PHYSICAL_TWIST_ON_SAME_PLANAR_SECTION_R6

/-! The real original Einstein–Maxwell source enters the
real entire transverse plane of C30R. One complex potential
works at every point of the chosen plane. No orientation
of the later DOC or independent Maxwell field is assumed. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped Manifold Topology ContDiff ComplexConjugate
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 2450000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace E S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_entire_plane_green_from_same_Maxwell
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃R≥H.R,∀(Q:E→L[ℝ]E),(∀x:E,‖Q x‖=‖x‖)→
    ∀(Z:ℝ),0<Z→R<Z/2→∀(v:NormPlane→ℝ),ContDiff ℝ 2 v→
      (∀x,|v x|≤normTransverseRadius Z x/4)→
      ∃φ:NormPlane→ℂ,
        let P := fun x=>normOriginalNullCollarChartC2 Q Z v (0,x)
        let planarTwist := normSameSectionTwist (sectionPullOne P H.normRealTailTwist)
        Differentiable ℝ φ ∧
        (∀x u,fderiv ℝ φ x u=
          (H.normRealTailElectricContraction (P x) (fderiv ℝ P x u):ℂ)+
          Complex.I*(H.normRealTailMagneticContraction (P x) (fderiv ℝ P x u):ℂ)) ∧
        ∀x,normDiv (fun y=>((planarTwist y).2,-(planarTwist y).1)) x=
          4*((starRingEnd ℂ) (normTransversePhi₁ φ x)*normTransversePhi₂ φ x).im := by
  obtain ⟨R₁,r₁,W⟩ := H.norm_actual_product_same_Maxwell_twist
  obtain ⟨R₂,_,Y⟩ := H.norm_actual_null_collar_same_Maxwell_primitive_C2
  refine ⟨max R₁ R₂,r₁.trans (le_max_left _ _),fun Q e Z hZ big v hv vb=>?_⟩
  let J := normOriginalNullCollarChartC2 Q Z v
  let L : NormPlane→L[ℝ]NormTransverseCylinder := ContinuousLinearMap.inr ℝ ℝ NormPlane
  let P := J ∘ L
  obtain ⟨F,hF⟩ := Y Q e Z hZ ((le_max_right R₁ R₂).trans_lt big) v hv vb
  let φ := F ∘ L
  have pass (x:NormPlane) : L x∈normOriginalTransverseUnitCollar (1/4) := by
    change (0:ℝ)∈Ioo (-(1/4)) (1/4)
    norm_num
  have regJ (x:NormTransverseCylinder) : ContDiffAt ℝ 2 J x := by
    let P₀ := normPhysicalTransverseCollarPoint Z v
    have s : ContDiffAt ℝ 2 P₀ x := norm_physical_transverse_collar_point_C2 Z hZ v x hv.contDiffAt
    have G : ContDiffAt ℝ 2 (fun y=>Q (P₀ y)) x := Q.contDiff.contDiffAt.comp x s
    exact normOriginalTailFrame.toContinuousLinearMap.contDiff.contDiffAt.comp x
      (contDiffAt_const.prodMk G)
  have regP (x:NormPlane) : ContDiffAt ℝ 2 P x := (regJ (L x)).comp x L.contDiff.contDiffAt
  have far (x:NormPlane) : R₁<‖(normOriginalTailFrame.symm (P x)).2‖ := by
    have G := (norm_physical_normalized_collar_stays_far Z hZ v (L x) vb (pass x)).1
    have H₀ : normOriginalTailFrame.symm (P x)=(0,Q (normPhysicalTransverseCollarPoint Z v (L x))) :=
      normOriginalTailFrame.symm_apply_apply _
    rw [H₀,e]
    exact ((le_max_left R₁ R₂).trans_lt big).trans_le G
  have regφ (x:NormPlane) : DifferentiableAt ℝ φ x :=
    ((hF (L x) (pass x)).1.comp x L.differentiableAt)
  have D (x u:NormPlane) : fderiv ℝ φ x u=
      (H.normRealTailElectricContraction (P x) (fderiv ℝ P x u):ℂ)+
      Complex.I*(H.normRealTailMagneticContraction (P x) (fderiv ℝ P x u):ℂ) := by
    have atx := hF (L x) (pass x)
    have jf : fderiv ℝ P x=(fderiv ℝ J (L x)).comp L :=
      (((regJ (L x)).differentiableAt (by decide)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
    have pf : fderiv ℝ φ x=(fderiv ℝ F (L x)).comp L :=
      (atx.1.hasFDerivAt.comp x L.hasFDerivAt).fderiv
    rw [pf,jf]
    exact atx.2 (L u)
  refine ⟨φ,regφ,D,fun x=>?_⟩
  obtain ⟨wr,wD⟩ := W (P x) (far x)
  exact norm_physical_planar_Maxwell_twist_green_source P H.normRealTailTwist
    H.normRealTailElectricContraction H.normRealTailMagneticContraction φ x (regP x) wr wD (D x)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_entire_plane_green_from_same_Maxwell
