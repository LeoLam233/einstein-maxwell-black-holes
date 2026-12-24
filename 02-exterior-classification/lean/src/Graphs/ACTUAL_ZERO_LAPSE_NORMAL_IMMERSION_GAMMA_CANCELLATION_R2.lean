import TOD4_HORIZONTAL_ACTUAL_QUADRATIC_NORMAL_CHART_R5
import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_KILLING_PULLBACK_HESSIAN_R2

/-! Rechart the actual immersion before applying the fixed-frame
Killing/Codazzi trace. The sole acceleration term is the genuine
quadratic second jet −Γ, which removes the original tangential
part of the second fundamental form. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 1250000 in
theorem actualGraph_immersion_second_under_same_true_spatial_rechart
    (G : Cov2) (j : SpaceModel→SpaceTimeModel) (F : SpaceModel→SpaceModel)
    (x a b : SpaceModel)
    (jC : ContDiffAt ℝ (1+1) j (F x)) (FC : ContDiffAt ℝ (1+1) F x)
    (near : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ F y ∧ DifferentiableAt ℝ j (F y)) :
    immersionSecond G (j∘F) x a b=
      immersionSecond G j (F x) (fderiv ℝ F x a) (fderiv ℝ F x b)+
      (fderiv ℝ j (F x)) (fderiv ℝ (fun y=>fderiv ℝ F y b) x a) := by
  let J := fderiv ℝ j (F x)
  let B := fderiv ℝ F x
  have dJ : DifferentiableAt ℝ (fderiv ℝ j) (F x) :=
    ((jC.fderiv_right (m:=1) (by simp)).differentiableAt (by decide))
  have dB : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((FC.fderiv_right (m:=1) (by simp)).differentiableAt (by decide))
  have hF (v : SpaceModel) : fderiv ℝ (j∘F) x v=J (B v) := by
    have H := (near.self_of_nhds.2.hasFDerivAt.comp x near.self_of_nhds.1.hasFDerivAt).fderiv
    exact congrArg (fun A : SpaceModel→L[ℝ]SpaceTimeModel=>A v) H
  have hB (v : SpaceModel) : DifferentiableAt ℝ (fun y=>fderiv ℝ F y v) x :=
    dB.clm_apply (differentiableAt_const v)
  have E : (fun y=>fderiv ℝ (j∘F) y b)=ᶠ[𝓝 x] (fun y=>fderiv ℝ j (F y) (fderiv ℝ F y b)) :=
    near.mono (fun y Y=>congrArg (fun L : SpaceModel→L[ℝ]SpaceTimeModel=>L b)
      (Y.2.hasFDerivAt.comp y Y.1.hasFDerivAt).fderiv)
  have D := ((dJ.hasFDerivAt.comp x near.self_of_nhds.1.hasFDerivAt).clm_apply (hB b).hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>fderiv ℝ j (F y) (fderiv ℝ F y b)) x=_ at D
  have D' : fderiv ℝ (fun y=>fderiv ℝ (j∘F) y b) x a=
      (fderiv ℝ (fderiv ℝ j) (F x)) (B a) (B b)+J (fderiv ℝ (fun y=>fderiv ℝ F y b) x a) := by
    rw [E.fderiv_eq,D]
    simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,Function.comp_apply,
      ContinuousLinearMap.flip_apply]
    change J (fderiv ℝ (fun y=>fderiv ℝ F y b) x a)+
      (fderiv ℝ (fderiv ℝ j) (F x)) (B a) (B b)=_
    exact add_comm _ _
  have dJF : DifferentiableAt ℝ (fderiv ℝ (j∘F)) x :=
    (((jC.comp x FC).fderiv_right (m:=1) (by simp)).differentiableAt (by decide))
  have H := (dJF.hasFDerivAt.clm_apply (hasFDerivAt_const (c:=b) x)).fderiv
  have H' : fderiv ℝ (fun y=>fderiv ℝ (j∘F) y b) x a =
      (fderiv ℝ (fderiv ℝ (j∘F)) x a) b := by
    rw [H]
    simp only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
  rw [immersionSecond_apply,immersionSecond_apply,hF a,hF b,←H',D']
  change _=_
  abel

theorem actualGraph_true_quadratic_normal_immersion_removes_tangential_acceleration
    (G : Cov2) (j : SpaceModel→SpaceTimeModel)
    (x : SpaceModel) (J : SpaceModel≃L[ℝ]SpaceModel) (Γ : HorizontalSpatialConnection)
    (sym : ∀ u v,Γ u v=Γ v u)
    (F₂ : ContDiffAt ℝ (1+1) (actualHorizontalNormalCoordinate x J Γ) 0)
    (j₂ : ContDiffAt ℝ (1+1) j x)
    (near : ∀ᶠ y in 𝓝 (0:SpaceModel),
      DifferentiableAt ℝ (actualHorizontalNormalCoordinate x J Γ) y ∧
      DifferentiableAt ℝ j (actualHorizontalNormalCoordinate x J Γ y))
    (n : SpaceTimeModel) (k : SpaceModel→SpaceModel→ℝ)
    (split : ∀ a b,immersionSecond G j x a b=fderiv ℝ j x (Γ a b)+k a b • n)
    (u v : SpaceModel) :
    immersionSecond G (j∘actualHorizontalNormalCoordinate x J Γ) 0 u v=k (J u) (J v) • n := by
  let F := actualHorizontalNormalCoordinate x J Γ
  have xread : F 0=x := actualHorizontal_normal_coordinate_value_zero x J Γ
  have dj : ContDiffAt ℝ (1+1) j (F 0) := xread.symm ▸ j₂
  have d₁ (z : SpaceModel) : fderiv ℝ F 0 z=J z := by
    rw [actualHorizontal_normal_coordinate_first x J Γ sym,map_zero,map_zero,zero_apply,sub_zero]
  have second := actualHorizontal_normal_coordinate_second x J Γ sym v
  have d₂ : fderiv ℝ (fun y=>fderiv ℝ F y v) 0 u= -Γ (J u) (J v) := by
    have H := congrArg (fun L : SpaceModel→L[ℝ]SpaceModel=>L u) second.fderiv
    exact H
  have h := actualGraph_immersion_second_under_same_true_spatial_rechart G j F 0 u v dj F₂ near
  rw [xread,d₁ u,d₁ v,d₂,split,map_neg] at h
  exact h.trans (by abel)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_immersion_second_under_same_true_spatial_rechart
#print axioms EMClassification.Tod4.actualGraph_true_quadratic_normal_immersion_removes_tangential_acceleration
