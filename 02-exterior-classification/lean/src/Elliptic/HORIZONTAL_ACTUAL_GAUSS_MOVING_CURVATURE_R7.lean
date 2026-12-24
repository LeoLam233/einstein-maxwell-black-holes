import TOD4_HORIZONTAL_AMBIENT_KOSZUL_R2

/-! Actual curvature in moving, not necessarily integrable,
horizontal vectors. The bracket of the two true lifts survives
with its vertical coefficient and feeds C30R's scalar Gauss. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section

def actualAmbientNablaLinear (G : Cov2) (V : SpaceTimeModel→SpaceTimeModel)
    (x : SpaceTimeModel) : SpaceTimeModel→L[ℝ]SpaceTimeModel :=
  fderiv ℝ V x+(chartGamma G x).flip (V x)

theorem actualAmbientNablaLinear_apply (G : Cov2) (V : SpaceTimeModel→SpaceTimeModel)
    (x a : SpaceTimeModel) :
    actualAmbientNablaLinear G V x a=normChartNabla G V x a := rfl

theorem actualAmbientNabla_moving_direction
    (G : Cov2) (V A B : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (M : MetricConnectionAt G x) (hV : ContDiffAt ℝ (1+1) V x) (hB : DifferentiableAt ℝ B x) :
    normChartNabla G (fun y=>normChartNabla G V y (B y)) x (A x) =
      normChartNabla G (fun y=>normChartNabla G V y (B x)) x (A x) +
      normChartNabla G V x (fderiv ℝ B x (A x)) := by
  let a := A x
  let D := fderiv ℝ V
  let Γ := chartGamma G
  let b' := fderiv ℝ B x a
  have hD : DifferentiableAt ℝ D x :=
    (hV.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have hV' : DifferentiableAt ℝ V x := hV.differentiableAt (by decide)
  have hDC₁ := hD.hasFDerivAt.clm_apply hB.hasFDerivAt
  have hDC₂ := hD.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜:=ℝ) (B x) x)
  have hGC₁ := (M.Γ.hasFDerivAt.clm_apply hB.hasFDerivAt).clm_apply hV'.hasFDerivAt
  have hGC₂ := (M.Γ.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜:=ℝ) (B x) x)).clm_apply hV'.hasFDerivAt
  have h₁ := congrArg (fun l : SpaceTimeModel→L[ℝ]SpaceTimeModel=>l a) (hDC₁.add hGC₁).fderiv
  have h₂ := congrArg (fun l : SpaceTimeModel→L[ℝ]SpaceTimeModel=>l a) (hDC₂.add hGC₂).fderiv
  simp only [add_apply,ContinuousLinearMap.comp_apply,zero_apply,map_zero,zero_add] at h₁ h₂
  change fderiv ℝ (fun y=>D y (B y)+Γ y (B y) (V y)) x a=
    (D x b'+fderiv ℝ D x a (B x))+
      (Γ x (B x) (D x a)+(Γ x b' (V x)+fderiv ℝ Γ x a (B x) (V x))) at h₁
  have HZ : (chartGamma G x).comp (0 : SpaceTimeModel→L[ℝ]SpaceTimeModel)=0 := by
    apply ContinuousLinearMap.ext
    intro z
    simp
  rw [HZ,zero_add] at h₂
  change fderiv ℝ (fun y=>D y (B x)+Γ y (B x) (V y)) x a=
    fderiv ℝ D x a (B x)+
      (Γ x (B x) (D x a)+fderiv ℝ Γ x a (B x) (V x)) at h₂
  change fderiv ℝ (fun y=>D y (B y)+Γ y (B y) (V y)) x a+
      Γ x a (D x (B x)+Γ x (B x) (V x))=
    fderiv ℝ (fun y=>D y (B x)+Γ y (B x) (V y)) x a+
      Γ x a (D x (B x)+Γ x (B x) (V x))+(D x b'+Γ x b' (V x))
  rw [h₁,h₂]
  abel

theorem actualAmbientCurvature_moving_direction
    (G : Cov2) (V A B : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (M : MetricConnectionAt G x) (hV : ContDiffAt ℝ (1+1) V x)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    normChartCurvature G x (A x) (B x) (V x)=
      normChartNabla G (fun y=>normChartNabla G V y (B y)) x (A x) -
      normChartNabla G (fun y=>normChartNabla G V y (A y)) x (B x) -
      normChartNabla G V x (chartTrueFieldBracket A B x) := by
  have h := norm_actual_ricci_commutator M hV (A x) (B x)
  unfold normChartNablaTwo at h
  rw [actualAmbientNabla_moving_direction G V A B x M hV hB,
    actualAmbientNabla_moving_direction G V B A x M hV hA]
  rw [←actualAmbientNablaLinear_apply G V x (fderiv ℝ B x (A x)),
    ←actualAmbientNablaLinear_apply G V x (fderiv ℝ A x (B x)),
    ←actualAmbientNablaLinear_apply G V x (chartTrueFieldBracket A B x)]
  rw [chartTrueFieldBracket,map_sub]
  have tt := congrArg (normChartNabla G V x) (M.torsion (A x) (B x))
  rw [tt] at h
  rw [←h]
  abel

theorem actualHorizontalCurvature_true_vertical_term
    (G : Cov2) (e : Ix3→SpaceTimeModel→SpaceTimeModel) (Y : SpaceTimeModel→SpaceTimeModel)
    (x : SpaceTimeModel) (M : MetricConnectionAt G x)
    (hR : ∀ i,ContDiffAt ℝ (1+1) (e i) x)
    (Ω : Ix3→Ix3→ℝ) (hΩ : ∀ i j,chartTrueFieldBracket (e i) (e j) x=Ω i j • Y x)
    (i j k l : Ix3) :
    chartB G x (normChartCurvature G x (e i x) (e j x) (e k x)) (e l x) =
      chartB G x (normChartNabla G (fun y=>normChartNabla G (e k) y (e j y)) x (e i x)) (e l x) -
      chartB G x (normChartNabla G (fun y=>normChartNabla G (e k) y (e i y)) x (e j x)) (e l x) -
      Ω i j*chartB G x (normChartNabla G (e k) x (Y x)) (e l x) := by
  rw [actualAmbientCurvature_moving_direction G (e k) (e i) (e j) x M (hR k)
    ((hR i).differentiableAt (by decide)) ((hR j).differentiableAt (by decide)),hΩ i j]
  have hS : normChartNabla G (e k) x (Ω i j • Y x)=Ω i j • normChartNabla G (e k) x (Y x) :=
    (actualAmbientNablaLinear G (e k) x).map_smul _ _
  rw [hS]
  simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualAmbientNabla_moving_direction
#print axioms EMClassification.Tod4.actualAmbientCurvature_moving_direction
#print axioms EMClassification.Tod4.actualHorizontalCurvature_true_vertical_term