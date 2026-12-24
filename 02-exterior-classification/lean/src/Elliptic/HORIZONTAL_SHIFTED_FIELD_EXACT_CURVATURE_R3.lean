import TOD4_HORIZONTAL_QUOTIENT_EXTERIOR_R7
import TOD4_HORIZONTAL_CURVATURE_FROM_PRIMITIVE_R3
import TOD4_HORIZONTAL_PHYSICAL_CURVATURE_PRIMITIVE_R2

/-! Combine the quotient identity, the true physical one-form
and its moving horizontal derivatives. This is the precise
geometric right side of the registered Re S in C30R §6.2. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def horizontalShiftedPrimitive (a ell : ℝ) (D : E→ℝ)
    (Yflat w : SectionCovector E) (dt : E →L[ℝ] ℝ) : SectionCovector E :=
  fun y => (1/2:ℝ) • Yflat y + (a/(2*ell)) • ((D y)⁻¹ • w y+dt)

theorem sectionExteriorAt_skew (A : SectionCovector E) (x U V : E) :
    sectionExteriorAt A x U V = -sectionExteriorAt A x V U := by
  unfold sectionExteriorAt
  simp only [sub_apply,ContinuousLinearMap.flip_apply]
  ring

theorem actualHorizontalShifted_exterior
    (a ell : ℝ) (D : E→ℝ) (Yflat w : SectionCovector E) (dt : E →L[ℝ] ℝ)
    (x U V T : E) (Θ : E →L[ℝ] E →L[ℝ] ℝ)
    (hD : DifferentiableAt ℝ D x) (hW : DifferentiableAt ℝ w x)
    (hY : DifferentiableAt ℝ Yflat x) (hd : D x ≠ 0) (hl : ell ≠ 0)
    (hΘ : Θ=sectionExteriorAt w x) (hTk : Θ T = fderiv ℝ D x) :
    sectionExteriorAt (horizontalShiftedPrimitive a ell D Yflat w dt) x U V =
      (1/2)*sectionExteriorAt Yflat x U V +
      (a/(2*ell*D x))*Θ (U+(w x U/D x) • T) (V+(w x V/D x) • T) := by
  let Q := horizontalDivideOne D w
  have hQ : DifferentiableAt ℝ Q x := (hD.inv hd).smul hW
  have hA : HasFDerivAt (horizontalShiftedPrimitive a ell D Yflat w dt)
      ((1/2:ℝ) • fderiv ℝ Yflat x + (a/(2*ell)) • fderiv ℝ Q x) x := by
    have hh := (hY.hasFDerivAt.const_smul (1/2:ℝ)).add
      ((hQ.hasFDerivAt.add_const dt).const_smul (a/(2*ell)))
    exact hh
  have hSk : ∀ u v, Θ u v= -Θ v u := by rw [hΘ]; exact sectionExteriorAt_skew w x
  rw [actualRankPull_exterior_primitive D w x T U V Θ hD hW hd hΘ hSk hTk]
  unfold sectionExteriorAt
  rw [hA.fderiv]
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.flip_apply]
  change _ = _ + a/(2*ell*D x)*(D x*(fderiv ℝ Q x U V-fderiv ℝ Q x V U))
  field_simp
  ring

theorem actualHorizontalShifted_curvature_read
    (a ell : ℝ) (D : E→ℝ) (Yflat w A : SectionCovector E) (dt : E →L[ℝ] ℝ)
    (x Y T : E) (U V : E→E) (Θ : E →L[ℝ] E →L[ℝ] ℝ) (m Ω : ℝ)
    (hD : DifferentiableAt ℝ D x) (hW : DifferentiableAt ℝ w x)
    (hY : DifferentiableAt ℝ Yflat x) (hd : D x ≠ 0) (hl : ell ≠ 0)
    (hΘ : Θ=sectionExteriorAt w x) (hTk : Θ T = fderiv ℝ D x)
    (hASame : horizontalShiftedPrimitive a ell D Yflat w dt =ᶠ[𝓝 x] A)
    (hA : DifferentiableAt ℝ A x) (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x)
    (hZU : ∀ᶠ y in 𝓝 x,A y (U y)=0) (hZV : ∀ᶠ y in 𝓝 x,A y (V y)=0)
    (hBracket : fderiv ℝ V x (U x)-fderiv ℝ U x (V x) = Ω • Y)
    (hSlot : A x Y=m) :
    (1/2)*sectionExteriorAt Yflat x (U x) (V x) +
      (a/(2*ell*D x))*Θ ((U x)+(w x (U x)/D x) • T) ((V x)+(w x (V x)/D x) • T) = -m*Ω := by
  rw [←actualHorizontalShifted_exterior a ell D Yflat w dt x (U x) (V x) T Θ hD hW hY hd hl hΘ hTk]
  unfold sectionExteriorAt
  rw [hASame.fderiv_eq]
  simp only [sub_apply,ContinuousLinearMap.flip_apply]
  rw [actualOneForm_derivative_on_moving_fields A U V x hA hU hV,hBracket]
  have hZU' : (fun y => A y (U y)) =ᶠ[𝓝 x] fun _ => (0:ℝ) := hZU
  have hZV' : (fun y => A y (V y)) =ᶠ[𝓝 x] fun _ => (0:ℝ) := hZV
  rw [hZU'.fderiv_eq,hZV'.fderiv_eq]
  have hZ : fderiv ℝ (fun _ : E => (0:ℝ)) x = 0 :=
    (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv
  rw [hZ,zero_apply,zero_apply,sub_self,map_smul,smul_eq_mul,hSlot]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.sectionExteriorAt_skew
#print axioms EMClassification.Tod4.actualHorizontalShifted_exterior
#print axioms EMClassification.Tod4.actualHorizontalShifted_curvature_read