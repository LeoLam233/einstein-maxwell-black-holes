import TOD2_NORM_ACTUAL_PRODUCT_MAXWELL_CLOSED_R9
import TOD2_NORM_TRANSVERSE_COLLAR_C2

/-! One potential on the entire transverse normalized collar.
Its two derivatives come from the original F and original
metric dual, with one product orientation. No independent
potential is chosen in each ambient chart. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped Manifold Topology ContDiff
noncomputable section
set_option maxRecDepth 4350
set_option maxHeartbeats 2300000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def normOriginalNullCollarChartC2 (Q : E→L[ℝ]E) (Z : ℝ) (v : NormPlane→ℝ)
    (a : NormTransverseCylinder) : V4 :=
  normOriginalTailFrame (0,Q (normPhysicalTransverseCollarPoint Z v a))

theorem ClassificationInput.norm_actual_null_collar_same_Maxwell_primitive_C2
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃R≥H.R,∀(Q : E→L[ℝ]E), (∀x:E,‖Q x‖=‖x‖)→
      ∀(Z : ℝ),0<Z→R<Z/2→∀(v:NormPlane→ℝ),ContDiff ℝ 2 v→
        (∀x,|v x|≤normTransverseRadius Z x/4)→
        ∃Φ:NormTransverseCylinder→ℂ,∀a∈normOriginalTransverseUnitCollar (1/4),
          let J := normOriginalNullCollarChartC2 Q Z v
          let A := sectionPullOne J H.normRealTailElectricContraction
          let B := sectionPullOne J H.normRealTailMagneticContraction
          DifferentiableAt ℝ Φ a ∧ ∀u,fderiv ℝ Φ a u=(A a u:ℂ)+Complex.I*(B a u:ℂ) := by
  obtain ⟨R,r,space⟩ := H.norm_actual_product_Maxwell_contractions_closed
  refine ⟨R,r,fun Q e Z z RZ v vreg height=>?_⟩
  let O := normOriginalTransverseUnitCollar (1/4)
  let J := normOriginalNullCollarChartC2 Q Z v
  let A := sectionPullOne J H.normRealTailElectricContraction
  let B := sectionPullOne J H.normRealTailMagneticContraction
  have regJ (a : NormTransverseCylinder) : ContDiffAt ℝ 2 J a := by
    let P := normPhysicalTransverseCollarPoint Z v
    have re : ContDiffAt ℝ 2 P a :=
      norm_physical_transverse_collar_point_C2 Z z v a vreg.contDiffAt
    have hQ : ContDiffAt ℝ 2 (fun b=>Q (P b)) a :=
      ContDiffAt.comp (g:=Q) (f:=P) a Q.contDiff.contDiffAt re
    exact normOriginalTailFrame.toContinuousLinearMap.contDiff.contDiffAt.comp a
      (contDiffAt_const.prodMk hQ)
  have op (a : NormTransverseCylinder) (ha : a∈O) :
      R<‖(normOriginalTailFrame.symm (J a)).2‖ := by
    have f := (norm_physical_normalized_collar_stays_far Z z v a height ha).1
    have q : normOriginalTailFrame.symm (J a)=(0,Q (normPhysicalTransverseCollarPoint Z v a)) :=
      normOriginalTailFrame.symm_apply_apply _
    rw [q,e]
    exact RZ.trans_le f
  have point (a : NormTransverseCylinder) (ha : a∈O) :
      (DifferentiableAt ℝ A a ∧ DifferentiableAt ℝ B a) ∧
      (∀u w,sectionExteriorAt A a u w=0) ∧ ∀u w,sectionExteriorAt B a u w=0 := by
    obtain ⟨⟨a₀,b₀⟩,dA,dB⟩ := space (J a) (op a ha)
    have h := regJ a
    have dj := h.differentiableAt (by decide)
    have dJ := (h.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
    refine ⟨⟨(a₀.comp a dj).clm_comp dJ,(b₀.comp a dj).clm_comp dJ⟩,
      fun u w=>?_,fun u w=>?_⟩
    · rw [show A=sectionPullOne J H.normRealTailElectricContraction from rfl,
        sectionExteriorOne_pull J H.normRealTailElectricContraction a u w h a₀]
      exact dA _ _
    · rw [show B=sectionPullOne J H.normRealTailMagneticContraction from rfl,
        sectionExteriorOne_pull J H.normRealTailMagneticContraction a u w h b₀]
      exact dB _ _
  exact norm_same_physical_collar_complex_primitive (1/4) A B
    (fun a ha=>(point a ha).1.1.differentiableWithinAt)
    (fun a ha=>(point a ha).1.2.differentiableWithinAt)
    (fun a ha=>(point a ha).2.1) (fun a ha=>(point a ha).2.2)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_null_collar_same_Maxwell_primitive_C2

