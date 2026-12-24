import TOD2_NORM_GAUSS_CHAIN_R2
import TOD2_NORM_ACTUAL_KILLING_FLOW_R2

/-! C30R L355–359 uses derivatives of component functions in a
moving physical frame on the original cut. The computation
keeps the ambient spacetime connection and all frame-slot errors. -/
namespace EMClassification
open Filter Set Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3900000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem norm_cut_component_transport_first (G : Cov2) (j A : E→F) (V : F→F)
    (x U : E) (M : MetricConnectionAt G (j x))
    (hj : DifferentiableAt ℝ j x) (hv : DifferentiableAt ℝ V (j x))
    (hA : DifferentiableAt ℝ A x) :
    fderiv ℝ (fun y=>chartB G (j y) (V (j y)) (A y)) x U=
      chartB G (j x) (normChartNabla G V (j x) (fderiv ℝ j x U)) (A x)+
      chartB G (j x) (V (j x)) (normCutPullNabla G j A x U) := by
  let r := normCutLine x U
  have z : normCutLine x U 0=x := by simp [normCutLine]
  have q := norm_cut_line_derivative j (A:=U) hj
  have w := hv.hasFDerivAt.comp_hasDerivAt_of_eq 0 q
    (show j x=(j∘r) 0 from (congrArg j z).symm)
  have v := norm_cut_line_derivative A (A:=U) hA
  have D := M.pair_deriv q (show (j∘r) 0=j x from congrArg j z) w v
  simp only [Function.comp_apply,z] at D
  have g := M.B.differentiableAt (by decide)
  have P : DifferentiableAt ℝ (fun y=>chartB G (j y) (V (j y)) (A y)) x := by
    have γ : DifferentiableAt ℝ (fun y:E=>chartB G (j y)) x :=
      DifferentiableAt.comp (g:=chartB G) (f:=j) x g hj
    have W : DifferentiableAt ℝ (fun y:E=>V (j y)) x := hv.comp x hj
    exact (γ.clm_apply W).clm_apply hA
  exact (norm_cut_line_derivative _ (A:=U) P).unique D

theorem norm_cut_moving_killing_gradient (G : Cov2) (j A : E→F) (V : F→F)
    (x U : E) (M : MetricConnectionAt G (j x))
    (hj : DifferentiableAt ℝ j x) (hv : ContDiffAt ℝ (1+1) V (j x))
    (hA : DifferentiableAt ℝ A x) :
    normCutPullNabla G j (fun y=>normChartNabla G V (j y) (A y)) x U =
      normChartNablaTwo G V (j x) (fderiv ℝ j x U) (A x)+
      normChartNabla G V (j x) (normCutPullNabla G j A x U) := by
  let r := normCutLine x U
  have z : normCutLine x U 0=x := by simp [normCutLine]
  have q := norm_cut_line_derivative j (A:=U) hj
  have a := norm_cut_line_derivative A (A:=U) hA
  have vd := hv.differentiableAt (by decide)
  have V₁ : DifferentiableAt ℝ (fderiv ℝ V) (j x) :=
    (hv.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have w := vd.hasFDerivAt.comp_hasDerivAt_of_eq 0 q
    (show j x=(j∘r) 0 from (congrArg j z).symm)
  have W := (V₁.hasFDerivAt.comp_hasDerivAt_of_eq 0 q
    (show j x=(j∘r) 0 from (congrArg j z).symm)).clm_apply a
  have T := M.gamma_deriv q (show (j∘r) 0=j x from congrArg j z) a w
  simp only [Function.comp_apply,z] at T W
  have g : DifferentiableAt ℝ (fun y:E=>chartGamma G (j y)) x :=
    DifferentiableAt.comp (g:=chartGamma G) (f:=j) x M.Γ hj
  have v1 : DifferentiableAt ℝ (fun y:E=>fderiv ℝ V (j y)) x := V₁.comp x hj
  have v0 : DifferentiableAt ℝ (fun y:E=>V (j y)) x := vd.comp x hj
  have P : DifferentiableAt ℝ (fun y=>normChartNabla G V (j y) (A y)) x :=
    (v1.clm_apply hA).add ((g.clm_apply hA).clm_apply v0)
  have b := W.add T
  have B := (norm_cut_line_derivative _ (A:=U) P).unique b
  unfold normCutPullNabla normChartNablaTwo
  rw [B]
  change _ =
    ((fderiv ℝ (fun y=>normChartNabla G V y (A x)) (j x)) (fderiv ℝ j x U)+
      chartGamma G (j x) (fderiv ℝ j x U) (normChartNabla G V (j x) (A x)))-
      normChartNabla G V (j x) (chartGamma G (j x) (fderiv ℝ j x U) (A x))+
      normChartNabla G V (j x) (fderiv ℝ A x U+chartGamma G (j x) (fderiv ℝ j x U) (A x))
  rw [norm_actual_nabla_field_derivative M hv (fderiv ℝ j x U) (A x)]
  unfold normChartNabla
  simp only [map_add,add_apply]
  abel

theorem norm_cut_component_transport_second (G : Cov2) (j A B : E→F) (V : F→F)
    (x U : E) (M : MetricConnectionAt G (j x))
    (hj : DifferentiableAt ℝ j x) (hv : ContDiffAt ℝ (1+1) V (j x))
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    fderiv ℝ (fun y=>chartB G (j y) (normChartNabla G V (j y) (A y)) (B y)) x U=
      chartB G (j x) (normChartNablaTwo G V (j x) (fderiv ℝ j x U) (A x)) (B x)+
      chartB G (j x) (normChartNabla G V (j x) (normCutPullNabla G j A x U)) (B x)+
      chartB G (j x) (normChartNabla G V (j x) (A x)) (normCutPullNabla G j B x U) := by
  let L := fun y=>normChartNabla G V (j y) (A y)
  have hΓ : DifferentiableAt ℝ (fun y:E=>chartGamma G (j y)) x :=
    DifferentiableAt.comp (g:=chartGamma G) (f:=j) x M.Γ hj
  have hV : DifferentiableAt ℝ (fun y:E=>V (j y)) x := (hv.differentiableAt (by decide)).comp x hj
  have hV₁ : DifferentiableAt ℝ (fun y:E=>fderiv ℝ V (j y)) x :=
    ((hv.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)).comp x hj
  have hL : DifferentiableAt ℝ L x := (hV₁.clm_apply hA).add ((hΓ.clm_apply hA).clm_apply hV)
  let r := normCutLine x U
  have z : normCutLine x U 0=x := by simp [normCutLine]
  have D := M.pair_deriv (norm_cut_line_derivative j (A:=U) hj)
    (show (j∘r) 0=j x from congrArg j z) (norm_cut_line_derivative L (A:=U) hL)
    (norm_cut_line_derivative B (A:=U) hB)
  simp only [Function.comp_apply,z] at D
  have hg : DifferentiableAt ℝ (fun y:E=>chartB G (j y)) x :=
    DifferentiableAt.comp (g:=chartB G) (f:=j) x (M.B.differentiableAt (by decide)) hj
  have P : DifferentiableAt ℝ (fun y=>chartB G (j y) (L y) (B y)) x := (hg.clm_apply hL).clm_apply hB
  have Q := (norm_cut_line_derivative _ (A:=U) P).unique D
  change fderiv ℝ (fun y=>chartB G (j y) (L y) (B y)) x U=_
  rw [Q]
  change chartB G (j x) (normCutPullNabla G j L x U) (B x)+
    chartB G (j x) (L x) (normCutPullNabla G j B x U)=_
  have hS : normCutPullNabla G j L x U=_ :=
    norm_cut_moving_killing_gradient G j A V x U M hj hv hA
  rw [hS]
  simp only [map_add,add_apply]
  rfl

end
end EMClassification
#print axioms EMClassification.norm_cut_component_transport_first
#print axioms EMClassification.norm_cut_moving_killing_gradient
#print axioms EMClassification.norm_cut_component_transport_second
