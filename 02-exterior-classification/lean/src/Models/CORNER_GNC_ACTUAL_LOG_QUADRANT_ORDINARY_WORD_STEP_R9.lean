import TOD2_CORNER_GNC_ACTUAL_LOG_QUADRANT_DENOMINATOR_EULER_R5

namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1500000 in
theorem gnc_actual_one_ordinary_word_loses_exactly_its_axis_power
    (κ:ℝ) (κ0:κ≠0) (p q:ℕ) (h:SpaceTimeModel→ℝ) (z:SpaceTimeModel)
    (A:0<axisRead 0 z) (B:0<axisRead 1 z)
    (F:DifferentiableAt ℝ h (gncActualLogQuadrant κ z)) (i:Ix4) :
    chartPartial (gncActualLogQuadrantWithAxisPowers κ p q h) z i=
      gncActualLogQuadrantWithAxisPowers κ (p+(if i=0 then 1 else 0))
        (q+(if i=1 then 1 else 0)) (gncActualLogQuadrantNumerator κ p q i h) z := by
  let a:=axisRead 0 z
  let b:=axisRead 1 z
  let D:=fun x:SpaceTimeModel=>axisRead 0 x^p*axisRead 1 x^q
  let U:=fun x:SpaceTimeModel=>h (gncActualLogQuadrant κ x)
  let y:=gncActualLogQuadrant κ z
  have A0 : a≠0 := A.ne'
  have B0 : b≠0 := B.ne'
  have D0 : D z≠0 := mul_ne_zero (pow_ne_zero _ A0) (pow_ne_zero _ B0)
  have Ud : DifferentiableAt ℝ U z :=
    F.comp z ((gnc_actual_log_quadrant_smoothAt κ z A).differentiableAt (by simp))
  have Dd : DifferentiableAt ℝ D z := ((axisRead 0).differentiableAt.pow p).mul
    ((axisRead 1).differentiableAt.pow q)
  have DS : ContDiffAt ℝ 1 D z := ((axisRead 0).contDiff.contDiffAt.pow p).mul
    ((axisRead 1).contDiff.contDiffAt.pow q)
  have DI : DifferentiableAt ℝ (fun x=> (D x)⁻¹) z := (DS.inv D0).differentiableAt (by simp)
  have Wd : DifferentiableAt ℝ (gncActualLogQuadrantWithAxisPowers κ p q h) z := by
    have W := Ud.mul DI
    convert W using 1
    ext x
    exact div_eq_mul_inv _ _
  have Quot (i:Ix4) :
      chartPartial (gncActualLogQuadrantWithAxisPowers κ p q h) z i =
        (chartPartial U z i*D z-U z*chartPartial D z i)/(D z)^2 := by
    let L:=fun t:ℝ=>z+t • eAxis i
    have D00 : D (L 0)≠0 := by simpa [L] using D0
    have H := (gnc_actual_chart_partial_reads_line_hasDerivAt U z i Ud).div
      (gnc_actual_chart_partial_reads_line_hasDerivAt D z i Dd) D00
    have W := gnc_actual_chart_partial_reads_line_hasDerivAt
      (gncActualLogQuadrantWithAxisPowers κ p q h) z i Wd
    have H' := W.unique H
    simpa only [zero_smul,add_zero] using H'
  have N (i:Ix4) := gnc_actual_log_quadrant_denominator_partial p q z i A0 B0
  have E := gnc_actual_log_quadrant_physical_euler_words h κ κ0 z A F
  change a*chartPartial U z 0=κ⁻¹*chartPartial h y 0+axisRead 1 y*chartPartial h y 1 ∧
    b*chartPartial U z 1=axisRead 1 y*chartPartial h y 1 ∧
    chartPartial U z 2=chartPartial h y 2 ∧ chartPartial U z 3=chartPartial h y 3 at E
  have I (j k:Ix4) : axisRead j (eAxis k)=if j=k then 1 else 0 := rfl
  let P (i:Ix4) : Prop := chartPartial (gncActualLogQuadrantWithAxisPowers κ p q h) z i=
    gncActualLogQuadrantWithAxisPowers κ (p+(if i=0 then 1 else 0))
      (q+(if i=1 then 1 else 0)) (gncActualLogQuadrantNumerator κ p q i h) z
  have P0 : P 0 := by
    dsimp only [P]
    rw [Quot 0,N 0]
    have e : chartPartial U z 0=(κ⁻¹*chartPartial h y 0+axisRead 1 y*chartPartial h y 1)/a :=
      (eq_div_iff A0).2 (by simpa only [mul_comm] using E.1)
    rw [e]
    norm_num [I,gncActualLogQuadrantWithAxisPowers,gncActualLogQuadrantNumerator,pow_succ]
    change ((κ⁻¹*chartPartial h y 0+axisRead 1 y*chartPartial h y 1)/a*(a^p*b^q)-
      h y*(a^p*b^q*((p:ℝ)/a)))/((a^p*b^q)*(a^p*b^q)) =
      (κ⁻¹*chartPartial h y 0+axisRead 1 y*chartPartial h y 1-(p:ℝ)*h y)/(a^p*a*b^q)
    field_simp [A0,B0]
  have P1 : P 1 := by
    dsimp only [P]
    rw [Quot 1,N 1]
    have e : chartPartial U z 1=(axisRead 1 y*chartPartial h y 1)/b :=
      (eq_div_iff B0).2 (by simpa only [mul_comm] using E.2.1)
    rw [e]
    norm_num [I,gncActualLogQuadrantWithAxisPowers,gncActualLogQuadrantNumerator,pow_succ]
    change ((axisRead 1 y*chartPartial h y 1)/b*(a^p*b^q)-h y*(a^p*b^q*((q:ℝ)/b)))/((a^p*b^q)*(a^p*b^q)) =
      (axisRead 1 y*chartPartial h y 1-(q:ℝ)*h y)/(a^p*(b^q*b))
    field_simp [A0,B0]
  have P2 : P 2 := by
    dsimp only [P]
    rw [Quot 2,N 2,E.2.2.1]
    norm_num [I,gncActualLogQuadrantWithAxisPowers,gncActualLogQuadrantNumerator]
    change (chartPartial h y 2*(a^p*b^q))/(a^p*b^q)^2=chartPartial h y 2/(a^p*b^q)
    field_simp [A0,B0]
  have P3 : P 3 := by
    dsimp only [P]
    rw [Quot 3,N 3,E.2.2.2]
    norm_num [I,gncActualLogQuadrantWithAxisPowers,gncActualLogQuadrantNumerator]
    change (chartPartial h y 3*(a^p*b^q))/(a^p*b^q)^2=chartPartial h y 3/(a^p*b^q)
    field_simp [A0,B0]
  change P i
  fin_cases i
  · exact P0
  · exact P1
  · exact P2
  · exact P3

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_one_ordinary_word_loses_exactly_its_axis_power
