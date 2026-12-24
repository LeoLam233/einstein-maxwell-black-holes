import TOD4_HORIZONTAL_PRODUCT_BRACKET_R2
import TOD4_SPATIAL_EXTERIOR_PULLBACK_R2

/-! C30R (mc), the geometric layer. The same time product
one-form annihilates every genuine horizontal lift and evaluates
to m on Y, so its exterior derivative reads the physical curvature. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

section Differential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actualOneForm_derivative_on_moving_fields
    (A : E → E →L[ℝ] ℝ) (U V : E → E) (x : E)
    (hA : DifferentiableAt ℝ A x) (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) :
    fderiv ℝ A x (U x) (V x)-fderiv ℝ A x (V x) (U x) =
      fderiv ℝ (fun y => A y (V y)) x (U x) -
        fderiv ℝ (fun y => A y (U y)) x (V x) -
        A x (fderiv ℝ V x (U x)-fderiv ℝ U x (V x)) := by
  have hOne (J : E → E) (hJ : DifferentiableAt ℝ J x) (w : E) :
      fderiv ℝ (fun y => A y (J y)) x w =
        fderiv ℝ A x w (J x) + A x (fderiv ℝ J x w) := by
    let a := hA.hasFDerivAt
    let j := hJ.hasFDerivAt
    have hd := congrArg (fun D : E →L[ℝ] ℝ => D w) (a.clm_apply j).fderiv
    simp only [add_apply,ContinuousLinearMap.comp_apply] at hd
    change fderiv ℝ (fun y => A y (J y)) x w =
      A x (fderiv ℝ J x w)+fderiv ℝ A x w (J x) at hd
    exact hd.trans (add_comm _ _)
  rw [hOne V hV,hOne U hU,map_sub]
  ring

end Differential

def horizontalTimeForm (a : ℝ) (α : SpaceModel → SpaceModel →L[ℝ] ℝ)
    (m : SpaceModel → ℝ) (y : HorizontalProduct) : HorizontalProduct →L[ℝ] ℝ :=
  (m y.2) • (a⁻¹ • ContinuousLinearMap.fst ℝ ℝ SpaceModel -
    (α y.2).comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel))

def horizontalAlphaSlots (α : SpaceModel → SpaceModel →L[ℝ] ℝ) : SpatialOneSlots :=
  fun y i => α y (horizontalSpatialAxis i)

theorem horizontalTimeForm_exact_reads
    (a : ℝ) (α : SpaceModel → SpaceModel →L[ℝ] ℝ) (m : SpaceModel → ℝ)
    (y : HorizontalProduct) (ha : a ≠ 0) :
    horizontalTimeForm a α m y (horizontalProductGenerator a y) = m y.2 ∧
    ∀ i, horizontalTimeForm a α m y (horizontalProductLift a (horizontalAlphaSlots α) i y) = 0 := by
  have hm (t : ℝ) (v : SpaceModel) :
      horizontalTimeForm a α m y (t,v) = m y.2*(a⁻¹*t-α y.2 v) := rfl
  constructor
  · change horizontalTimeForm a α m y (a,0) = m y.2
    rw [hm,inv_mul_cancel₀ ha,map_zero,sub_zero,mul_one]
  · intro i
    change horizontalTimeForm a α m y (a*α y.2 (horizontalSpatialAxis i),horizontalSpatialAxis i) = 0
    rw [hm,←mul_assoc,inv_mul_cancel₀ ha,one_mul,sub_self,mul_zero]

theorem actualHorizontalCurvature_reads_exterior_timeForm
    (a : ℝ) (α : SpaceModel → SpaceModel →L[ℝ] ℝ) (m : SpaceModel → ℝ)
    (x : HorizontalProduct) (i j : Ix3) (ha : a ≠ 0)
    (hα : DifferentiableAt ℝ α x.2) (hm : DifferentiableAt ℝ m x.2) :
    let A := horizontalTimeForm a α m
    let v := horizontalProductLift a (horizontalAlphaSlots α)
    fderiv ℝ A x (v i x) (v j x) - fderiv ℝ A x (v j x) (v i x) =
      -m x.2 * spatialWrittenCurl (horizontalAlphaSlots α) x.2 i j := by
  let A := horizontalTimeForm a α m
  let v := horizontalProductLift a (horizontalAlphaSlots α)
  let S := ContinuousLinearMap.snd ℝ ℝ SpaceModel
  have hA : DifferentiableAt ℝ A x := by
    have hα' : DifferentiableAt ℝ (fun y : HorizontalProduct => (α y.2).comp S) x :=
      (hα.comp x S.differentiableAt).clm_comp (differentiableAt_const S)
    apply (hm.comp x S.differentiableAt).smul
    exact (differentiableAt_const _).sub hα'
  have hαS (k : Ix3) : DifferentiableAt ℝ (fun y => horizontalAlphaSlots α y k) x.2 :=
    hα.clm_apply (differentiableAt_const (horizontalSpatialAxis k))
  have hv (k : Ix3) : DifferentiableAt ℝ (v k) x := by
    have hC := ((hαS k).hasFDerivAt.comp x S.hasFDerivAt).const_mul a
    exact (hC.prodMk (hasFDerivAt_const (horizontalSpatialAxis k) x)).differentiableAt
  have hZero (k : Ix3) : (fun y => A y (v k y)) = fun _ => 0 :=
    funext (fun y => (horizontalTimeForm_exact_reads a α m y ha).2 k)
  have hΩ : writtenProductBracket (v i) (v j) x =
      spatialWrittenCurl (horizontalAlphaSlots α) x.2 i j • horizontalProductGenerator a x :=
    (horizontalProductBracket_actual a (horizontalAlphaSlots α) i j x hαS).2
  dsimp only
  rw [actualOneForm_derivative_on_moving_fields A (v i) (v j) x hA (hv i) (hv j),
    hZero j,hZero i]
  change _ - _ - A x (writtenProductBracket (v i) (v j) x) = _
  rw [hΩ]
  have hY : A x (horizontalProductGenerator a x)=m x.2 :=
    (horizontalTimeForm_exact_reads a α m x ha).1
  have hZ : fderiv ℝ (fun _ : HorizontalProduct => (0:ℝ)) x = 0 :=
    (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv
  rw [hZ]
  simp only [zero_apply,sub_self,map_smul,smul_eq_mul,hY]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOneForm_derivative_on_moving_fields
#print axioms EMClassification.Tod4.horizontalTimeForm_exact_reads
#print axioms EMClassification.Tod4.actualHorizontalCurvature_reads_exterior_timeForm