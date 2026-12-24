import TOD4_SPATIAL_EXTERIOR_PULLBACK_R2
import integration_tod3.StationaryActualCurvFieldPhysical

/-! The real written one-form array and the actual continuous
covector have identical exterior derivatives. This is the
coordinate bridge between the registered physical Re S and the
horizontal shifted primitive; it fixes all chart signs. -/
namespace EMClassification.Tod4
open Set Filter Function
open Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology BigOperators
noncomputable section

def actualWrittenOneLinear (a : Ix4→ℝ) : SpaceTimeModel →L[ℝ] ℝ :=
  ∑ i : Ix4, a i • axisRead i

theorem actualWrittenOneLinear_axis (a : Ix4→ℝ) (i : Ix4) :
    actualWrittenOneLinear a (eAxis i)=a i := by
  classical
  unfold actualWrittenOneLinear
  simp only [sum_apply,smul_apply,smul_eq_mul]
  have hh (j : Ix4) : axisRead j (eAxis i)=if j=i then 1 else 0 := by
    rfl
  simp [hh,mul_ite]

theorem actualWrittenOneLinear_value (a : Ix4→ℝ) (u : SpaceTimeModel) :
    actualWrittenOneLinear a u = ∑ i : Ix4,a i*u i := by
  unfold actualWrittenOneLinear
  simp only [sum_apply,smul_apply,smul_eq_mul]
  rfl

theorem actualWrittenOneLinear_differentientiable (A : SpaceTimeModel→Ix4→ℝ)
    (x : SpaceTimeModel) (h : ∀ i,DifferentiableAt ℝ (fun y => A y i) x) :
    DifferentiableAt ℝ (fun y => actualWrittenOneLinear (A y)) x := by
  unfold actualWrittenOneLinear
  exact DifferentiableAt.fun_sum (fun i _ => (h i).smul (differentiableAt_const (axisRead i)))

theorem sectionExteriorAt_axis_writtenZeta (A : SpaceTimeModel→Ix4→ℝ) (x : SpaceTimeModel)
    (h : ∀ i,DifferentiableAt ℝ (fun y => A y i) x) (i j : Ix4) :
    sectionExteriorAt (fun y => actualWrittenOneLinear (A y)) x (eAxis i) (eAxis j) =
      writtenZetaExterior A x i j := by
  let L := fun y => actualWrittenOneLinear (A y)
  have hL : DifferentiableAt ℝ L x := actualWrittenOneLinear_differentientiable A x h
  have hd (i j : Ix4) : fderiv ℝ L x (eAxis i) (eAxis j)=chartPartial (fun y => A y j) x i := by
    have hJ : HasFDerivAt (fun _ : SpaceTimeModel => eAxis j) 0 x :=
      hasFDerivAt_const (𝕜:=ℝ) (eAxis j) x
    have hz := congrArg (fun P : SpaceTimeModel→L[ℝ] ℝ => P (eAxis i))
      (hL.hasFDerivAt.clm_apply hJ).fderiv
    have hh : (fun y => L y (eAxis j))=fun y => A y j :=
      funext fun y => actualWrittenOneLinear_axis (A y) j
    rw [hh] at hz
    unfold chartPartial
    simpa using hz.symm
  unfold sectionExteriorAt writtenZetaExterior chartOnePartial
  simp only [sub_apply,ContinuousLinearMap.flip_apply]
  rw [hd,hd]

theorem actualWrittenTwoForm_determined_by_axes
    (C B : SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ)
    (h : ∀ i j,C (eAxis i) (eAxis j)=B (eAxis i) (eAxis j)) (u v : SpaceTimeModel) :
    C u v=B u v := by
  rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul,h]

theorem sectionExteriorAt_is_same_writtenZeta (A : SpaceTimeModel→Ix4→ℝ) (x u v : SpaceTimeModel)
    (h : ∀ i,DifferentiableAt ℝ (fun y => A y i) x) :
    sectionExteriorAt (fun y => actualWrittenOneLinear (A y)) x u v =
      chartB (writtenZetaExterior A) x u v := by
  apply actualWrittenTwoForm_determined_by_axes
  intro i j
  rw [sectionExteriorAt_axis_writtenZeta A x h,chartB_axes]

theorem actualRegistered_real_combined_form (p j : ℝ) (P1 P2 : Two)
    (a b : Ix4) :
    (addForms P2 (scaleForm (star (Complex.mk p j)) P1) a b).re =
      (P2 a b).re + p*(P1 a b).re + j*(P1 a b).im := by
  simp [addForms,scaleForm,Complex.mul_re]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualWrittenOneLinear_axis
#print axioms EMClassification.Tod4.actualWrittenOneLinear_value
#print axioms EMClassification.Tod4.sectionExteriorAt_axis_writtenZeta
#print axioms EMClassification.Tod4.sectionExteriorAt_is_same_writtenZeta
#print axioms EMClassification.Tod4.actualRegistered_real_combined_form