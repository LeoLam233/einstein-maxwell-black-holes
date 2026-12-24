import TOD4_HORIZONTAL_ACTUAL_GAUSS_MOVING_CURVATURE_R7

/-! At a single quotient point use the genuine quadratic
coordinate change with second jet −Γ. This creates the normal
chart used in C30R, rather than assigning zero Christoffels. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section

abbrev HorizontalSpatialConnection := SpaceModel→L[ℝ]SpaceModel→L[ℝ]SpaceModel
abbrev HorizontalSpatialBilinear := SpaceModel→L[ℝ]SpaceModel→L[ℝ]ℝ

def actualHorizontalNormalCoordinate
    (x : SpaceModel) (J : SpaceModel≃L[ℝ]SpaceModel) (Γ : HorizontalSpatialConnection)
    (y : SpaceModel) : SpaceModel :=
  x+J y-(1/2:ℝ) • Γ (J y) (J y)

theorem actualHorizontal_normal_coordinate_value_zero
    (x : SpaceModel) (J : SpaceModel≃L[ℝ]SpaceModel) (Γ : HorizontalSpatialConnection) :
    actualHorizontalNormalCoordinate x J Γ 0=x := by
  simp [actualHorizontalNormalCoordinate]

theorem actualHorizontal_normal_coordinate_first
    (x : SpaceModel) (J : SpaceModel≃L[ℝ]SpaceModel) (Γ : HorizontalSpatialConnection)
    (hΓ : ∀ u v,Γ u v=Γ v u) (y u : SpaceModel) :
    fderiv ℝ (actualHorizontalNormalCoordinate x J Γ) y u=
      J u-Γ (J y) (J u) := by
  let L := J.toContinuousLinearMap
  have H₁ : HasFDerivAt (fun z=>Γ (J z)) (Γ.comp L) y :=
    Γ.hasFDerivAt.comp y L.hasFDerivAt
  have H₂ := (H₁.clm_apply L.hasFDerivAt).const_smul (1/2:ℝ)
  have A := ((L.hasFDerivAt.const_add x).sub H₂).fderiv
  have B := congrArg (fun M : SpaceModel→L[ℝ]SpaceModel=>M u) A
  change fderiv ℝ (actualHorizontalNormalCoordinate x J Γ) y u=(L-
    (1/2 : ℝ) • ((Γ (J y)).comp L+(Γ.comp L).flip (J y))) u at B
  rw [B]
  simp only [sub_apply,smul_apply,add_apply,ContinuousLinearMap.comp_apply]
  change J u-(1/2:ℝ) • (Γ (J y) (J u)+Γ (J u) (J y))=_
  rw [hΓ (J u) (J y),←two_smul ℝ,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul]

theorem actualHorizontal_normal_coordinate_second
    (x : SpaceModel) (J : SpaceModel≃L[ℝ]SpaceModel) (Γ : HorizontalSpatialConnection)
    (hΓ : ∀ u v,Γ u v=Γ v u) (u : SpaceModel) :
    let E : SpaceModel→L[ℝ]SpaceModel :=
      (ContinuousLinearMap.apply ℝ _ (J u)).comp (Γ.comp J.toContinuousLinearMap)
    HasFDerivAt (fun y=>fderiv ℝ (actualHorizontalNormalCoordinate x J Γ) y u)
      (-E) (0:SpaceModel) := by
  dsimp only
  simp_rw [actualHorizontal_normal_coordinate_first x J Γ hΓ]
  let E : SpaceModel→L[ℝ]SpaceModel :=
    (ContinuousLinearMap.apply ℝ _ (J u)).comp (Γ.comp J.toContinuousLinearMap)
  have H : HasFDerivAt (fun y=>J u-E y) (-E) (0:SpaceModel) := by
    have B := (hasFDerivAt_const (𝕜:=ℝ) (J u) (0:SpaceModel)).sub E.hasFDerivAt
    change HasFDerivAt ((fun _ : SpaceModel=>J u)-(E : SpaceModel→SpaceModel)) (-E) (0:SpaceModel)
    simpa only [zero_sub] using B
  exact H

theorem actualHorizontal_normal_pull_metric_derivative_zero
    (h : SpaceModel→HorizontalSpatialBilinear) (x : SpaceModel)
    (J : SpaceModel≃L[ℝ]SpaceModel) (Γ : HorizontalSpatialConnection)
    (hh : DifferentiableAt ℝ h x) (hΓ : ∀ u v,Γ u v=Γ v u)
    (compat : ∀ d u v,fderiv ℝ h x d u v=h x (Γ d u) v+h x u (Γ d v))
    (u v w : SpaceModel) :
    let F := actualHorizontalNormalCoordinate x J Γ
    fderiv ℝ (fun y=>h (F y) (fderiv ℝ F y u) (fderiv ℝ F y v)) 0 w=0 := by
  dsimp only
  let F := actualHorizontalNormalCoordinate x J Γ
  let L := J.toContinuousLinearMap
  have f0 : F 0=x := actualHorizontal_normal_coordinate_value_zero x J Γ
  have s (r : SpaceModel) : fderiv ℝ F 0 r=J r := by
    rw [actualHorizontal_normal_coordinate_first x J Γ hΓ, map_zero,map_zero,zero_apply,sub_zero]
  have df : HasFDerivAt F L 0 := by
    have H₁ : HasFDerivAt (fun z=>Γ (J z)) (Γ.comp L) 0 :=
      Γ.hasFDerivAt.comp 0 L.hasFDerivAt
    have R := ((L.hasFDerivAt.const_add x).sub ((H₁.clm_apply L.hasFDerivAt).const_smul (1/2:ℝ)))
    refine R.congr_fderiv ?_
    ext d
    simp [L]
  have hh' : HasFDerivAt h (fderiv ℝ h x) (F 0) := f0.symm ▸ hh.hasFDerivAt
  have hp : HasFDerivAt (h ∘ F) ((fderiv ℝ h x).comp L) (0:SpaceModel) := by
    exact HasFDerivAt.comp (g:=h) (f:=F) (0:SpaceModel) hh' df
  have Du := actualHorizontal_normal_coordinate_second x J Γ hΓ u
  have Dv := actualHorizontal_normal_coordinate_second x J Γ hΓ v
  have H := ((hp.clm_apply Du).clm_apply Dv).fderiv
  have Z := congrArg (fun R : SpaceModel→L[ℝ]ℝ=>R w) H
  change fderiv ℝ (fun y=>h (F y) (fderiv ℝ F y u) (fderiv ℝ F y v)) 0 w=_ at Z
  change fderiv ℝ (fun y=>h (F y) (fderiv ℝ F y u) (fderiv ℝ F y v)) 0 w=0
  rw [Z]
  have a (r : SpaceModel) : fderiv ℝ (actualHorizontalNormalCoordinate x J Γ) 0 r=J r := s r
  have H₀ : (h ∘ F) 0=h x := congrArg h f0
  simp only [add_apply,ContinuousLinearMap.comp_apply,neg_apply,ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearEquiv.coe_coe,map_neg,a,H₀]
  change -(h x (J u) (Γ (J w) (J v)))+
    (-(h x (Γ (J w) (J u)) (J v))+fderiv ℝ h x (J w) (J u) (J v))=0
  rw [compat]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontal_normal_coordinate_first
#print axioms EMClassification.Tod4.actualHorizontal_normal_coordinate_second
#print axioms EMClassification.Tod4.actualHorizontal_normal_pull_metric_derivative_zero