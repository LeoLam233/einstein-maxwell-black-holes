import TOD4_SPATIAL_EXTERIOR_PULLBACK_R2
import TOD2_NORM_ORIGINAL_FIXED_TWIST_LIFTED_FORM
import TOD2_NORM_TRANSVERSE_MAXWELL_ENERGY_R3

/-! C30R local twist source on the actual transverse section.
Both φ rows and wForm are pulled by the very same derivative of the
section; the factor four and its sign survive the pullback. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped Topology ContDiff ComplexConjugate
noncomputable section
set_option maxRecDepth 3860
set_option maxHeartbeats 2400000

def normSameSectionTwist (a : SectionCovector NormPlane) : NormPlane→NormPlane :=
  fun x=>(a x (1,0),a x (0,1))

theorem norm_same_section_twist_curl_eq_exterior
    (a : SectionCovector NormPlane) (x : NormPlane) (h : DifferentiableAt ℝ a x) :
    normDiv (fun y=>((normSameSectionTwist a y).2,-(normSameSectionTwist a y).1)) x=
      sectionExteriorAt a x (1,0) (0,1) := by
  let X : NormPlane := (1,0)
  let Y : NormPlane := (0,1)
  let D := fderiv ℝ a x
  have f (u : NormPlane) : HasFDerivAt (fun y=>a y u)
      ((ContinuousLinearMap.apply ℝ ℝ u).comp D) x :=
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x h.hasFDerivAt
  have e : HasFDerivAt (fun y=>(a y Y,-a y X))
      (((ContinuousLinearMap.apply ℝ ℝ Y).comp D).prod (-((ContinuousLinearMap.apply ℝ ℝ X).comp D))) x :=
    (f Y).prodMk (f X).neg
  unfold normDiv
  change (fderiv ℝ (fun y=>(a y Y,-a y X)) x X).1+
    (fderiv ℝ (fun y=>(a y Y,-a y X)) x Y).2=_
  rw [e.fderiv]
  change D X Y - D Y X=D X Y - D Y X
  rfl

theorem norm_physical_planar_Maxwell_twist_green_source
    (P : NormPlane→SpaceTimeModel) (wForm A B : SectionCovector SpaceTimeModel)
    (φ : NormPlane→ℂ) (x : NormPlane)
    (regP : ContDiffAt ℝ 2 P x) (regwForm : DifferentiableAt ℝ wForm (P x))
    (sameEM : ∀u v,sectionExteriorAt wForm (P x) u v=
      4*(A (P x) u*B (P x) v-A (P x) v*B (P x) u))
    (sameφ : ∀u,fderiv ℝ φ x u=
      (A (P x) (fderiv ℝ P x u):ℂ)+Complex.I*(B (P x) (fderiv ℝ P x u):ℂ)) :
    let planarTwist := normSameSectionTwist (sectionPullOne P wForm)
    normDiv (fun y=>((planarTwist y).2,-(planarTwist y).1)) x=
      4*((starRingEnd ℂ) (normTransversePhi₁ φ x)*normTransversePhi₂ φ x).im := by
  intro planarTwist
  have M : DifferentiableAt ℝ (sectionPullOne P wForm) x := by
    have D : DifferentiableAt ℝ P x := regP.differentiableAt (by decide)
    have hp := (regP.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
    unfold sectionPullOne
    exact (regwForm.comp x D).clm_comp hp
  change normDiv (fun y=>((normSameSectionTwist (sectionPullOne P wForm) y).2,
    -(normSameSectionTwist (sectionPullOne P wForm) y).1)) x=_
  rw [norm_same_section_twist_curl_eq_exterior _ _ M,
    sectionExteriorOne_pull P wForm x (1,0) (0,1) regP regwForm,sameEM]
  unfold normTransversePhi₁ normTransversePhi₂
  rw [sameφ (1,0),sameφ (0,1)]
  simp only [Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,zero_mul,mul_zero,
    sub_zero,one_mul,zero_add]
  ring

end
end EMClassification
#print axioms EMClassification.norm_same_section_twist_curl_eq_exterior
#print axioms EMClassification.norm_physical_planar_Maxwell_twist_green_source
