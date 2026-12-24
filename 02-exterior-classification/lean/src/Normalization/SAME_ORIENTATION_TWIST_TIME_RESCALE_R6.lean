import TOD2_NORM_ACTUAL_COLLAR_PULLED_MAXWELL_CLOSED
import TOD2_NORM_ORIGINAL_FIXED_TRANSVERSE_MIXED_SOURCE

/-! One constant time normalization rescales the actual
twist by a⁻² and both Maxwell contractions by a⁻¹.  A
reversal of spatial orientation reverses the actual dual
and twist together.  The nonlinear section pullback is
performed on all three fields with the same map. -/
namespace EMClassification
open Set Filter Tod4 Function
open scoped ContDiff Topology
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1800000

theorem norm_section_exterior_const_scale
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (w : SectionCovector X) (x u v : X) (c : ℝ)
    (hw : DifferentiableAt ℝ w x) :
    sectionExteriorAt (fun y=>c • w y) x u v=c*sectionExteriorAt w x u v := by
  have D := (hw.hasFDerivAt.const_smul c).fderiv
  unfold sectionExteriorAt
  change fderiv ℝ (c • w) x u v-fderiv ℝ (c • w) x v u=_
  rw [D]
  simp only [_root_.smul_apply,smul_eq_mul]
  change c*(fderiv ℝ w x u v)-c*(fderiv ℝ w x v u)=
    c*(fderiv ℝ w x u v-fderiv ℝ w x v u)
  ring

theorem norm_same_real_twist_Maxwell_rechart_rescale
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : X→Y) (x : X) (W A B : SectionCovector Y)
    (regP : ContDiffAt ℝ 2 P x) (regW : DifferentiableAt ℝ W (P x))
    (a s : ℝ) (_ha : 0<a)
    (source : ∀u v,sectionExteriorAt W (P x) u v=4*(A (P x) u*B (P x) v-A (P x) v*B (P x) u)) :
    let w := fun y=>(s*(a⁻¹)^2) • sectionPullOne P W y
    let e := fun y=>a⁻¹ • sectionPullOne P A y
    let b := fun y=>(s*a⁻¹) • sectionPullOne P B y
    DifferentiableAt ℝ w x ∧
      ∀u v,sectionExteriorAt w x u v=4*(e x u*b x v-e x v*b x u) := by
  intro w e b
  have Dp := (regP.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have dp := regP.differentiableAt (by decide)
  have dW : DifferentiableAt ℝ (sectionPullOne P W) x :=
    (regW.comp x dp).clm_comp Dp
  refine ⟨(show DifferentiableAt ℝ ((s*(a⁻¹)^2) • sectionPullOne P W) x from dW.const_smul _),fun u v=>?_⟩
  change sectionExteriorAt (fun y=>(s*(a⁻¹)^2) • sectionPullOne P W y) x u v=_
  rw [norm_section_exterior_const_scale _ x u v _ dW,sectionExteriorOne_pull P W x u v regP regW,source]
  unfold e b sectionPullOne
  simp only [_root_.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply]
  ring

end
end EMClassification
#print axioms EMClassification.norm_same_real_twist_Maxwell_rechart_rescale

