import C30RTod5TheActualInverseScreenMakesTheSameOriginalNonstationaryPressureConcaveAlongEveryTruePhysicalSlopeChord
import C30RTod6TheActualTimelikeVerticalReaderPaysTheInverseSpatialConormalScreenAndItsFourUniformFiniteMaximalJetPricesInTheVerySameLorentzMetric

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "M4" => Matrix Ix4 Ix4 ℝ

/-- A genuinely timelike vertical in the *same* Lorentz metric pays
the nonnegative inverse spatial screen, hence convex interpolation
of the same pressures at a fixed physical event. -/
theorem c30rTod5_the_actual_metric_time_leg_and_original_lorentz_frame_pay_concavity_of_its_own_native_pressure_for_all_slope_chords
    (A:M4)(Au:IsUnit A.det)(time:A 0 0<0)
    (F:∃L:E≃L[ℝ]E,∀x y,actualFillingPair4 A x y=graphMinkowskiPair (L x) (L y))
    (u v:V)(t:ℝ)(tp:0≤t)(t1:t≤1):
    t*c30rTod5OwnMatrixConormalPressure (A,u)+(1-t)*c30rTod5OwnMatrixConormalPressure (A,v)
      ≤c30rTod5OwnMatrixConormalPressure (A,t•u+(1-t)•v):=by
  obtain ⟨L,lg⟩:=F
  have screen(x:V):0≤∑i:Ix3,∑j:Ix3,A⁻¹ i.succ j.succ*x i*x j:=by
    let v:=actualAxisRepack.symm (0,x)
    have v0:v 0=0:=rfl
    have vs(i:Ix3):v i.succ=x i:=rfl
    have p:=c30rTod6_the_actual_timelike_vertical_in_the_original_lorentz_writer_gives_its_own_inverse_conormal_screen
      A Au L lg time v v0
    have r:chartB (fun _=>A⁻¹) 0 v v=(∑i:Ix3,∑j:Ix3,A⁻¹ i.succ j.succ*x i*x j):=by
      rw [chartB_eval,Fin.sum_univ_succ]
      simp only [v0,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,vs]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_succ]
      simp only [v0,mul_zero,zero_mul,zero_add,vs,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _=>by ring)
    exact r ▸ p
  exact c30rTod5_the_true_inverse_spatial_screen_pays_its_own_exact_concave_pressure_interpolation_for_all_tilted_slopes
    A⁻¹ u v t tp t1 screen

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_metric_time_leg_and_original_lorentz_frame_pay_concavity_of_its_own_native_pressure_for_all_slope_chords
