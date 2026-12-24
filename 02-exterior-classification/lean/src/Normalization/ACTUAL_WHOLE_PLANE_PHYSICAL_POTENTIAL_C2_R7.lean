import TOD2_NORM_ACTUAL_WHOLE_PLANE_GREEN_SOURCE_R2
import TOD2_NORM_ACTUAL_PRODUCT_MAXWELL_C1_R5

/-! Improve the actual global transverse primitive in the
same Green identity from differentiable to C². The original
Maxwell pullbacks provide all of its first derivative. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold Topology ContDiff Matrix BigOperators ComplexConjugate
noncomputable section
set_option maxRecDepth 4720
set_option maxHeartbeats 4380000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel

theorem norm_same_complex_primitive_C2_from_two_actual_derivative_covectors
    {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (φ:X→ℂ) (A B:SectionCovector X) (r:Differentiable ℝ φ)
    (a:ContDiff ℝ 1 A) (b:ContDiff ℝ 1 B)
    (d:∀x u,fderiv ℝ φ x u=(A x u:ℂ)+Complex.I*(B x u:ℂ)) :
    ContDiff ℝ 2 φ := by
  let L : ℝ→L[ℝ]ℂ := Complex.ofRealCLM
  let R : ℝ→L[ℝ]ℂ := ContinuousLinearMap.toSpanSingleton ℝ Complex.I
  have h : fderiv ℝ φ=(fun x=>L.comp (A x)+R.comp (B x)) := by
    funext x
    apply ContinuousLinearMap.ext
    intro u
    rw [d]
    simp [L,R,Complex.real_smul,mul_comm]
  change ContDiff ℝ (1+1) φ
  apply contDiff_succ_iff_fderiv.mpr
  refine ⟨r,by simp,?_⟩
  rw [h]
  exact (contDiff_const.clm_comp a).add (contDiff_const.clm_comp b)

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace V4 M] [ChartedSpace E S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_entire_plane_C2_source_same_physical_field
    (H:ClassificationInput (M:=M) (S:=S)) :
    ∃R≥H.R,∀(Q:E→L[ℝ]E),(∀x:E,‖Q x‖=‖x‖)→
      ∀(Z:ℝ),0<Z→R<Z/2→∀(v:NormPlane→ℝ),ContDiff ℝ 2 v→
        (∀x,|v x|≤normTransverseRadius Z x/4)→
        ∃φ:NormPlane→ℂ,
          let P := fun x=>normOriginalNullCollarChartC2 Q Z v (0,x)
          let W := sectionPullOne P H.normRealTailTwist
          ContDiff ℝ 2 φ ∧ Differentiable ℝ W ∧
            (∀x u,fderiv ℝ φ x u=
              (H.normRealTailElectricContraction (P x) (fderiv ℝ P x u):ℂ)+
              Complex.I*(H.normRealTailMagneticContraction (P x) (fderiv ℝ P x u):ℂ)) ∧
            ∀x u v,sectionExteriorAt W x u v=
              4*(star (fderiv ℝ φ x u)*fderiv ℝ φ x v).im := by
  obtain ⟨R₁,r₁,W⟩ := H.norm_actual_product_same_Maxwell_twist
  obtain ⟨R₂,_,M⟩ := H.norm_actual_product_Maxwell_contractions_C1
  obtain ⟨R₃,_,P⟩ := H.norm_actual_entire_plane_green_from_same_Maxwell
  let R := max R₁ (max R₂ R₃)
  refine ⟨R,r₁.trans (le_max_left _ _),fun Q e Z z0 bz v vreg vamp=>?_⟩
  have b₁ : R₁<Z/2 := (le_max_left R₁ (max R₂ R₃)).trans_lt bz
  have b₂ : R₂<Z/2 := ((le_max_left R₂ R₃).trans (le_max_right R₁ _)).trans_lt bz
  have b₃ : R₃<Z/2 := ((le_max_right R₂ R₃).trans (le_max_right R₁ _)).trans_lt bz
  let J := normOriginalNullCollarChartC2 Q Z v
  let L : NormPlane→L[ℝ]NormTransverseCylinder := ContinuousLinearMap.inr ℝ ℝ NormPlane
  let K := J ∘ L
  let A := sectionPullOne K H.normRealTailElectricContraction
  let B := sectionPullOne K H.normRealTailMagneticContraction
  let W₀ := sectionPullOne K H.normRealTailTwist
  have regJ (x:NormTransverseCylinder) : ContDiffAt ℝ 2 J x := by
    let P₀ := normPhysicalTransverseCollarPoint Z v
    have s : ContDiffAt ℝ 2 P₀ x := norm_physical_transverse_collar_point_C2 Z z0 v x vreg.contDiffAt
    have G : ContDiffAt ℝ 2 (fun y=>Q (P₀ y)) x := Q.contDiff.contDiffAt.comp x s
    exact normOriginalTailFrame.toContinuousLinearMap.contDiff.contDiffAt.comp x (contDiffAt_const.prodMk G)
  have rd (x:NormPlane) : ContDiffAt ℝ 2 K x := (regJ (L x)).comp x L.contDiff.contDiffAt
  have far (x:NormPlane) : Z/2≤‖(normOriginalTailFrame.symm (K x)).2‖ := by
    have pass : L x∈normOriginalTransverseUnitCollar (1/4) := by
      change (0:ℝ)∈Ioo (-(1/4)) (1/4)
      norm_num
    have t := (norm_physical_normalized_collar_stays_far Z z0 v (L x) vamp pass).1
    have E₀ : normOriginalTailFrame.symm (K x)=(0,Q (normPhysicalTransverseCollarPoint Z v (L x))) :=
      normOriginalTailFrame.symm_apply_apply _
    rw [E₀,e]
    exact t
  have hf (x:NormPlane) := M (K x) (b₂.trans_le (far x))
  have w (x:NormPlane) := W (K x) (b₁.trans_le (far x))
  have DA (x:NormPlane) : ContDiffAt ℝ 1 A x :=
    ((hf x).1.comp x ((rd x).of_le (by decide))).clm_comp ((rd x).fderiv_right (m:=1) (by decide))
  have DB (x:NormPlane) : ContDiffAt ℝ 1 B x :=
    ((hf x).2.comp x ((rd x).of_le (by decide))).clm_comp ((rd x).fderiv_right (m:=1) (by decide))
  have DW (x:NormPlane) : DifferentiableAt ℝ W₀ x :=
    ((w x).1.comp x ((rd x).differentiableAt (by decide))).clm_comp
      (((rd x).fderiv_right (m:=1) (by decide)).differentiableAt (by decide))
  obtain ⟨φ,cφ,get,_⟩ := P Q e Z z0 b₃ v vreg vamp
  refine ⟨φ,norm_same_complex_primitive_C2_from_two_actual_derivative_covectors φ A B cφ
    (contDiff_iff_contDiffAt.mpr DA) (contDiff_iff_contDiffAt.mpr DB) get,DW,get,?_⟩
  intro x u v
  change sectionExteriorAt W₀ x u v=_
  rw [show W₀=sectionPullOne K H.normRealTailTwist by rfl,
    sectionExteriorOne_pull K H.normRealTailTwist x u v (rd x) (w x).1,(w x).2,get,get]
  change 4*(A x u*B x v-A x v*B x u)=
    4*(star ((A x u:ℂ)+Complex.I*(B x u:ℂ))*((A x v:ℂ)+Complex.I*(B x v:ℂ))).im
  simp [Complex.mul_im]
  ring

end
end EMClassification
#print axioms EMClassification.norm_same_complex_primitive_C2_from_two_actual_derivative_covectors
#print axioms EMClassification.ClassificationInput.norm_actual_entire_plane_C2_source_same_physical_field
