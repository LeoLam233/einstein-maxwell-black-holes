import TOD4_HORIZONTAL_PRODUCT_BRACKET_R2
import integration_tod3.StationaryPrimitiveNormalized

/-! At zero horizontal curvature the prescribed global spatial form
itself is the spatial primitive. The true `w=(1-D)dτ+w_sp` is then
exactly the C30R primitive on the same stationary product, without
any auxiliary vanishing-period assumption. -/
namespace EMClassification.Tod4
open Set Filter Function Tod3.StationaryPrimitive
open scoped Topology ContDiff
noncomputable section

def horizontalUnitTime : HorizontalProduct := (1,0)

def productSpatialInsert (U : SpaceModel) : HorizontalProduct := (0,U)

def horizontalExplicitPrimitive (D : HorizontalProduct → ℝ)
    (P : SpaceModel → SpaceModel →L[ℝ] ℝ) (x : HorizontalProduct) :
    HorizontalProduct →L[ℝ] ℝ :=
  (1-D x) • ContinuousLinearMap.fst ℝ ℝ SpaceModel +
    (P x.2).comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel)

theorem horizontalExplicitPrimitive_slots (D : HorizontalProduct → ℝ)
    (P : SpaceModel → SpaceModel →L[ℝ] ℝ) (x U : HorizontalProduct) :
    horizontalExplicitPrimitive D P x U = (1-D x)*U.1+P x.2 U.2 := rfl

theorem trueStationaryTwoForm_split (B : TwoCLM HorizontalProduct)
    (dD : HorizontalProduct →L[ℝ] ℝ)
    (hT : B horizontalUnitTime = dD)
    (hSk : ∀ U V, B U V = -B V U) (U V : HorizontalProduct) :
    B U V = U.1*dD V-V.1*dD U+B (productSpatialInsert U.2) (productSpatialInsert V.2) := by
  have h0 : B horizontalUnitTime horizontalUnitTime = 0 := by
    linarith only [hSk horizontalUnitTime horizontalUnitTime]
  have hd0 : dD horizontalUnitTime = 0 := by rw [←hT]; exact h0
  have hdec (U : HorizontalProduct) :
      U.1 • horizontalUnitTime + productSpatialInsert U.2 = U := by
    rcases U with ⟨t,u⟩
    simp [horizontalUnitTime,productSpatialInsert]
  have hCov (U : HorizontalProduct) : dD (productSpatialInsert U.2) = dD U := by
    calc
      _ = dD (U.1 • horizontalUnitTime + productSpatialInsert U.2) := by
        rw [map_add,map_smul,hd0,smul_zero,zero_add]
      _ = _ := by rw [hdec U]
  have hleft (Z : HorizontalProduct) : B horizontalUnitTime Z = dD Z := congrArg (fun C => C Z) hT
  have hright (Z : HorizontalProduct) : B Z horizontalUnitTime = -dD Z := by
    rw [hSk Z horizontalUnitTime,hleft]
  conv_lhs => rw [← hdec U,← hdec V]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,h0,hleft,hright,hCov]
  ring

theorem horizontalExplicitPrimitive_pair_deriv
    (D : HorizontalProduct → ℝ) (P : SpaceModel → SpaceModel →L[ℝ] ℝ)
    (x U V : HorizontalProduct)
    (hD : DifferentiableAt ℝ D x) (hP : DifferentiableAt ℝ P x.2) :
    fderiv ℝ (horizontalExplicitPrimitive D P) x U V =
      -fderiv ℝ D x U*V.1 + fderiv ℝ P x.2 U.2 V.2 := by
  let S := ContinuousLinearMap.snd ℝ ℝ SpaceModel
  let R := ContinuousLinearMap.fst ℝ ℝ SpaceModel
  have hDP : DifferentiableAt ℝ (fun z : HorizontalProduct => (P z.2).comp S) x :=
    (hP.comp x S.differentiableAt).clm_comp (differentiableAt_const S)
  have hW : DifferentiableAt ℝ (horizontalExplicitPrimitive D P) x := by
    unfold horizontalExplicitPrimitive
    let Q := ContinuousLinearMap.toSpanSingleton ℝ R
    have hC : DifferentiableAt ℝ (fun y : HorizontalProduct => 1-D y) x :=
      (differentiableAt_const (1:ℝ)).sub hD
    exact (Q.differentiableAt.comp x hC).add hDP
  have hread : fderiv ℝ (fun y => horizontalExplicitPrimitive D P y V) x U =
      fderiv ℝ (horizontalExplicitPrimitive D P) x U V := by
    have h := ((ContinuousLinearMap.apply ℝ ℝ V).hasFDerivAt.comp x hW.hasFDerivAt).fderiv
    exact congrArg (fun T : HorizontalProduct →L[ℝ] ℝ => T U) h
  have dPP : HasFDerivAt (fun y : HorizontalProduct => P y.2 V.2)
      ((fderiv ℝ P x.2 U.2 V.2) • (0 : HorizontalProduct →L[ℝ] ℝ) +
        ((ContinuousLinearMap.apply ℝ ℝ V.2).comp (fderiv ℝ P x.2)).comp S) x := by
    rw [smul_zero,zero_add]
    change HasFDerivAt ((fun z : SpaceModel => (P z) V.2) ∘ S) _ x
    exact ((ContinuousLinearMap.apply ℝ ℝ V.2).hasFDerivAt.comp x.2 hP.hasFDerivAt).comp x S.hasFDerivAt
  have dS := (((hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).sub hD.hasFDerivAt).mul_const V.1).add dPP
  have hDer := congrArg (fun T : HorizontalProduct →L[ℝ] ℝ => T U) dS.fderiv
  have hS : S U = U.2 := rfl
  let F := fun y : HorizontalProduct => (1-D y)*V.1+P y.2 V.2
  have hEq : (fun y => horizontalExplicitPrimitive D P y V) = F := by
    funext y
    exact horizontalExplicitPrimitive_slots D P y V
  change fderiv ℝ F x U = _ at hDer
  rw [←hread,hEq]
  have h' : fderiv ℝ F x U = V.1 * (-(fderiv ℝ D x U)) + fderiv ℝ P x.2 U.2 V.2 := by
    simpa only [add_apply,sub_apply,zero_apply,zero_sub,smul_zero,neg_apply,
      zero_add,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply,hS] using hDer
  exact h'.trans (by ring)

theorem actualPrimitive_after_zeroHorizontalCurvature
    (D : HorizontalProduct → ℝ) (P : SpaceModel → SpaceModel →L[ℝ] ℝ)
    (x : HorizontalProduct) (Θ : TwoCLM HorizontalProduct)
    (hD : DifferentiableAt ℝ D x) (hP : DifferentiableAt ℝ P x.2)
    (hT : Θ horizontalUnitTime = fderiv ℝ D x)
    (hSk : ∀ U V, Θ U V = -Θ V U)
    (hSpace : ∀ u v, fderiv ℝ P x.2 u v - fderiv ℝ P x.2 v u =
      Θ (productSpatialInsert u) (productSpatialInsert v)) :
    horizontalExplicitPrimitive D P x horizontalUnitTime = 1-D x ∧
      (∀ U V, fderiv ℝ (horizontalExplicitPrimitive D P) x U V -
        fderiv ℝ (horizontalExplicitPrimitive D P) x V U = Θ U V) ∧
      fderiv ℝ (horizontalExplicitPrimitive D P) x horizontalUnitTime = 0 := by
  have hz : Θ horizontalUnitTime horizontalUnitTime = 0 := by
    linarith only [hSk horizontalUnitTime horizontalUnitTime]
  have hzD : fderiv ℝ D x horizontalUnitTime = 0 := by rw [←hT]; exact hz
  refine ⟨?_,?_,?_⟩
  · simp [horizontalExplicitPrimitive_slots,horizontalUnitTime]
  · intro U V
    rw [horizontalExplicitPrimitive_pair_deriv D P x U V hD hP,
      horizontalExplicitPrimitive_pair_deriv D P x V U hD hP, trueStationaryTwoForm_split Θ _ hT hSk U V,
      ← hSpace]
    ring
  · apply ContinuousLinearMap.ext
    intro V
    rw [horizontalExplicitPrimitive_pair_deriv D P x horizontalUnitTime V hD hP,hzD]
    simp [horizontalUnitTime]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.trueStationaryTwoForm_split
#print axioms EMClassification.Tod4.horizontalExplicitPrimitive_pair_deriv
#print axioms EMClassification.Tod4.actualPrimitive_after_zeroHorizontalCurvature
