import TOD2_CORNER_GNC_ACTUAL_INVERSE_RADIAL_LEADING_FACTORS_R2
import TOD2_CORNER_GNC_TRUE_TIME_VARIATION_CHRISTOFFEL
import TOD2_CORNER_GNC_ACTUAL_RICCI_TIME_VARIATION_R2

/-! Same GNC angular Christoffel variation at L2117–L2120.
Retain an explicit actual scalar remainder before collecting its
Taylor order, so the principal two derivatives are not a model
substitute for the original physical Levi-Civita connection. -/
namespace EMClassification.WedgeEdge
open Set Filter
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open EMClassification.Tod3.ChartCovariance EMClassification.KNConverse
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def gncTrueAngularRadialConnectionRemainder
    (κ:ℝ) (f1 h2 h3 g22 g23 g33:SpaceTimeModel→ℝ) (i j:GIx) (x:SpaceTimeModel) : ℝ :=
  let r := axisRead 1 x
  let g := gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*f1 z) h2 h3 g22 g23 g33
  let h := fun (a:GIx)=>if a=2 then h2 else h3
  r*(chartPartial (h j) x i+chartPartial (h i) x j+
    gncActualShift2 (h2 x) (h3 x) (g22 x) (g23 x) (g33 x)*gncActualConnectionLowerTerm g x 2 i j+
    gncActualShift3 (h2 x) (h3 x) (g22 x) (g23 x) (g33 x)*gncActualConnectionLowerTerm g x 3 i j)-
  r^2*gncActualRadialQuadratic (f1 x) (h2 x) (h3 x) (g22 x) (g23 x) (g33 x)*
    chartPartial (fun z=>g z i j) x 1

theorem gnc_actual_Gamma_radial_time_variation_with_exact_remainder
    (κ:ℝ) (f1 h2 h3 g22 g23 g33:SpaceTimeModel→ℝ) (x:SpaceTimeModel)
    (i j:GIx) (hi:i=2∨i=3) (hj:j=2∨j=3)
    (N:∀ᶠ z in 𝓝 x,gncScreenDet (g22 z) (g23 z) (g33 z)≠0 ∧
      DifferentiableAt ℝ h2 z ∧ DifferentiableAt ℝ h3 z)
    (smooth:ContDiffAt ℝ 2 (fun z=>gncActualRadialMetric
      (fun w=> -2*κ+axisRead 1 w*f1 w) h2 h3 g22 g23 g33 z i j) x)
    (Γ:DifferentiableAt ℝ (fun z=>christoffel (gncActualRadialMetric
      (fun w=> -2*κ+axisRead 1 w*f1 w) h2 h3 g22 g23 g33) z 1 i j) x)
    (E:DifferentiableAt ℝ (gncTrueAngularRadialConnectionRemainder κ f1 h2 h3 g22 g23 g33 i j) x) :
    let g := gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*f1 z) h2 h3 g22 g23 g33
    let p := fun z=>chartPartial (fun y=>g y i j) z 0
    2*chartPartial (fun y=>christoffel g y 1 i j) x 0 =
      -(chartPartial p x 0+2*κ*axisRead 1 x*chartPartial p x 1)+
      chartPartial (gncTrueAngularRadialConnectionRemainder κ f1 h2 h3 g22 g23 g33 i j) x 0 := by
  let g := gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*f1 z) h2 h3 g22 g23 g33
  let u := fun y=>g y i j
  let p := fun z=>chartPartial u z 0
  let d := fun z=>chartPartial u z 1
  let W := fun z=>axisRead 1 z*d z
  let R := gncTrueAngularRadialConnectionRemainder κ f1 h2 h3 g22 g23 g33 i j
  let S := fun z=> -(p z+2*κ*W z)
  let C := fun z=>christoffel g z 1 i j
  have G : (fun z=>2*C z)=ᶠ[𝓝 x](fun z=>S z+R z) := N.mono fun z ⟨D,d2,d3⟩=>by
    have A := gnc_actual_upper_radial_connection_exact_main_and_remainder κ f1 h2 h3 g22 g23 g33 z D d2 d3 i j hi hj
    change 2*C z=-(p z+2*κ*axisRead 1 z*d z)+
      axisRead 1 z*(chartPartial (if j=2 then h2 else h3) z i+
        chartPartial (if i=2 then h2 else h3) z j+
        gncActualShift2 (h2 z) (h3 z) (g22 z) (g23 z) (g33 z)*gncActualConnectionLowerTerm g z 2 i j+
        gncActualShift3 (h2 z) (h3 z) (g22 z) (g23 z) (g33 z)*gncActualConnectionLowerTerm g z 3 i j)-
      (axisRead 1 z)^2*gncActualRadialQuadratic (f1 z) (h2 z) (h3 z) (g22 z) (g23 z) (g33 z)*d z at A
    change 2*C z=S z+R z
    unfold S R gncTrueAngularRadialConnectionRemainder W
    rw [A]
    ring
  have D : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (smooth.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  have dp : DifferentiableAt ℝ p x :=
    (ContinuousLinearMap.apply ℝ ℝ (eAxis 0)).differentiableAt.comp x D
  have dd : DifferentiableAt ℝ d x :=
    (ContinuousLinearMap.apply ℝ ℝ (eAxis 1)).differentiableAt.comp x D
  have dw : DifferentiableAt ℝ W x := (axisRead 1).differentiableAt.mul dd
  have ds : DifferentiableAt ℝ S x := (dp.add ((differentiableAt_const _).mul dw)).neg
  have BB : chartPartial (fun z=>2*C z) x 0=chartPartial (fun z=>S z+R z) x 0 := by
    unfold chartPartial
    rw [G.fderiv_eq]
  have sRead : chartPartial S x 0= -(chartPartial p x 0+2*κ*chartPartial W x 0) := by
    have K := kn_scaling_actual_chart_partial W x (2*κ) 0 dw
    have Q := actual_written_partial_add p (fun z=>2*κ*W z) x 0 dp
      ((differentiableAt_const _).mul dw)
    unfold S
    have minus := kn_scaling_actual_chart_partial (fun z=>p z+2*κ*W z) x (-1) 0
      (dp.add ((differentiableAt_const _).mul dw))
    have E : (fun z=> -(p z+2*κ*W z))=(fun z=>(-1:ℝ)*(p z+2*κ*W z)) := by
      funext z
      ring
    rw [E,minus,Q,K]
    ring
  have Wread : chartPartial W x 0=axisRead 1 x*chartPartial p x 1 := by
    rw [show chartPartial W x 0=axisRead 1 x*chartPartial d x 0 from
      gnc_actual_radial_factor_chart_partial_tangent d x dd 0 (by decide)]
    exact congrArg (fun z:ℝ=>axisRead 1 x*z)
      (actual_scalarChartPartial_second_symm u x smooth 0 1)
  rw [kn_scaling_actual_chart_partial C x 2 0 Γ,
    actual_written_partial_add S R x 0 ds E,sRead,Wread] at BB
  change 2*chartPartial C x 0=_
  rw [BB]
  ring

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_Gamma_radial_time_variation_with_exact_remainder
