
import C30RSeatHorizontalNativeFramePair
import TOD4_HORIZONTAL_SHIFTED_FIELD_EXACT_CURVATURE_R3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryRicci Tod3.StationaryTransform Tod3.ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

/-- Pointwise reading of the actual shifted primitive in the non-flat
time-affine product. Before subtracting the exact differential of
graph height, it reads (a/(2*ell)) times that differential, not zero,
on the original lifted tangent. Its value on aT is exactly m. -/
theorem c30rTod5_actual_native_shifted_primitive_reads_the_clock_and_the_original_unflattened_graph_leg
    (g A : Cov2) (z : SpaceTimeModel) (b : V4) (δ L ell a s : ℝ)
    (rank : A z=actualRankMetric (g z) stationTime b δ)
    (δ0 : δ≠0) (L0 : L≠0) (ell0 : ell≠0) (s1 : 1+s≠0)
    (norm : b 0=1-δ)
    (Lprice : L*(1+ell*chartB g z (eAxis 0) (eAxis 0))=δ)
    (a2 : a^2=1-s^2) (ellEq : ell=(1-s)/(1+s)) :
    let T := eAxis 0
    let w := fun _=>c30rGaugeOne b
    let Yflat := fun x=>chartB A x (a • T)
    let β := horizontalShiftedPrimitive a ell (fun _=>δ) Yflat w (axisRead 0)
    β z (a • T)=(1+s)^2/(2*L) ∧
    ∀ U : SpaceTimeModel,
      β z (c30rNativeGaugeLift g z ell L b U)=(a/(2*ell))*axisRead 0 U := by
  intro T w Yflat β
  let B := c30rGaugeOne b
  let γ := chartB g z T
  let dt := axisRead 0
  let R := c30rCoordinateRankLift b δ
  have Bt : B T=1-δ := (c30rGaugeOne_axis b 0).trans norm
  have dtT : dt T=1 := rfl
  have RL (U : SpaceTimeModel) : R U=U+(B U/δ) • T := by
    change U+(δ⁻¹*B U) • T=_
    rw [div_eq_mul_inv,mul_comm]
  have RT : R T=δ⁻¹ • T := by
    rw [RL,Bt]
    calc
      _ = (1+(1-δ)/δ) • T := by rw [add_smul,one_smul]
      _ = _ := by
        have c : 1+(1-δ)/δ=δ⁻¹ := by field_simp [δ0]; ring
        rw [c]
  have lower (U : SpaceTimeModel) : chartB A z T U=γ U+(B U/δ)*γ T := by
    rw [c30rRankAtOriginalVectorBilinear g A z b δ rank T U]
    change δ*chartB g z (R T) (R U)=_
    rw [RT,RL U]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,map_add]
    change δ*(δ⁻¹*γ U+(B U/δ)*(δ⁻¹*γ T))=γ U+(B U/δ)*γ T
    field_simp [δ0] <;> ring
  have Lp : L*(1+ell*γ T)=δ := Lprice
  have fraction (U : SpaceTimeModel) : (1+ell*γ T)*(B U/δ)=B U/L := by
    apply (eq_div_iff L0).2
    calc
      _ = (L*(1+ell*γ T))*(B U/δ) := by ring
      _ = B U := by rw [Lp]; field_simp [δ0] <;> ring
  have val (U : SpaceTimeModel) :
      β z U = (a/(2*ell*L))*(ell*L*γ U+B U+L*dt U) := by
    change (1/2)*chartB A z (a • T) U+(a/(2*ell))*(δ⁻¹*B U+dt U) = _
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,lower]
    have expr :
        (1/2)* (a*(γ U+B U/δ*γ T))+(a/(2*ell))*(δ⁻¹*B U+dt U) =
          (a/(2*ell))*(ell*γ U+(1+ell*γ T)*(B U/δ)+dt U) := by
      field_simp [δ0,ell0]
      ring
    rw [expr,fraction]
    field_simp [ell0,L0]
  have onT : ell*L*γ T+B T+L*dt T=1 := by
    rw [Bt,dtT]
    nlinarith only [Lp]
  have rel : a^2=ell*(1+s)^2 := by
    rw [a2,ellEq]
    field_simp [s1]
    ring
  refine ⟨?_,?_⟩
  · rw [map_smul,smul_eq_mul,val T,onT,mul_one]
    calc
      _ = a^2/(2*ell*L) := by ring
      _ = _ := by rw [rel]; field_simp [ell0,L0]
  · intro U
    let c := -ell*L*γ U-B U
    change β z (U+c • T)=_
    rw [val]
    simp only [map_add,map_smul,smul_eq_mul]
    have e : ell*L*(γ U+c*γ T)+(B U+c*B T)+L*(dt U+c*dt T) =
        ell*L*γ U+B U+L*dt U+c*(ell*L*γ T+B T+L*dt T) := by ring
    rw [e,onT,mul_one]
    have er : ell*L*γ U+B U+L*dt U+c=L*dt U := by unfold c; ring
    rw [er]
    field_simp [ell0,L0] <;> ring

#print axioms c30rTod5_actual_native_shifted_primitive_reads_the_clock_and_the_original_unflattened_graph_leg
end
end EMClassification.Tod4
