import C30RTod5TheExactDegenerateGaussianClockAndLogDepthHaveTheirOriginalShearedCoframeAndNoExtraAngularDerivativeR2

namespace EMClassification.Tod4
open Set Filter Function Matrix WedgeEdge
open Tod3.StationaryPrimitive
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
abbrev C30RTod5GaussianChartModel := ℝ×(ℝ×(ℝ×ℝ))

private def nativeColumnTime : C30RTod5GaussianChartModel→L[ℝ]ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ×(ℝ×ℝ))
private def nativeColumnRadius : C30RTod5GaussianChartModel→L[ℝ]ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×(ℝ×ℝ)))
private def nativeColumnAngle : C30RTod5GaussianChartModel→L[ℝ](ℝ×ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×(ℝ×ℝ)))

/-- The same time, strictly spatial radial, and two native angular
columns as the original differentiated clock, as one linear frame. -/
def c30rTod5GaussianNativeClockFrame (a σ r : ℝ) :
    C30RTod5GaussianChartModel→L[ℝ]SpaceTimeModel :=
  (((σ*r⁻¹) • nativeColumnTime+(a/r) • nativeColumnRadius).smulRight (eAxis 0))+
    ((r • nativeColumnRadius).smulRight (eAxis 1))+
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp nativeColumnAngle).smulRight (eAxis 2))+
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp nativeColumnAngle).smulRight (eAxis 3))

theorem c30rTod5_the_same_gaussian_power_clock_frame_writes_the_original_columns
    (a σ r : ℝ) (w : C30RTod5GaussianChartModel) :
    c30rTod5GaussianNativeClockFrame a σ r w=c30rTod5GaussianSpatialTemporalColumns a σ r w := by
  simp only [c30rTod5GaussianNativeClockFrame,c30rTod5GaussianSpatialTemporalColumns,nativeColumnTime,
    nativeColumnRadius,nativeColumnAngle,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    smul_eq_mul] <;> rfl

theorem c30rTod5_the_actual_gaussian_power_clock_shear_has_an_exact_full_native_inverse
    (a σ r : ℝ) (σ₂ : σ^2=1) (rp : 0<r) :
    Function.Bijective (c30rTod5GaussianNativeClockFrame a σ r) := by
  let F := c30rTod5GaussianNativeClockFrame a σ r
  let K : SpaceTimeModel→C30RTod5GaussianChartModel := fun v=>
    (σ*r*(axisRead 0 v-(a/r)*(axisRead 1 v/r)),
      (axisRead 1 v/r,(axisRead 2 v,axisRead 3 v)))
  have r0:=rp.ne'
  have rd (i j:Ix4) : axisRead i (eAxis j)=if i=j then 1 else 0 := by
    simp [axisRead,eAxis,eq_comm]
  have c0(w:C30RTod5GaussianChartModel) : axisRead 0 (F w)=σ*r⁻¹*w.1+(a/r)*w.2.1 := by
    rw [c30rTod5_the_same_gaussian_power_clock_frame_writes_the_original_columns]
    norm_num [c30rTod5GaussianSpatialTemporalColumns,map_add,map_smul,smul_eq_mul,rd]
  have c1(w:C30RTod5GaussianChartModel) : axisRead 1 (F w)=r*w.2.1 := by
    rw [c30rTod5_the_same_gaussian_power_clock_frame_writes_the_original_columns]
    norm_num [c30rTod5GaussianSpatialTemporalColumns,map_add,map_smul,smul_eq_mul,rd]
  have c2(w:C30RTod5GaussianChartModel) : axisRead 2 (F w)=w.2.2.1 := by
    rw [c30rTod5_the_same_gaussian_power_clock_frame_writes_the_original_columns]
    norm_num [c30rTod5GaussianSpatialTemporalColumns,map_add,map_smul,smul_eq_mul,rd]
  have c3(w:C30RTod5GaussianChartModel) : axisRead 3 (F w)=w.2.2.2 := by
    rw [c30rTod5_the_same_gaussian_power_clock_frame_writes_the_original_columns]
    norm_num [c30rTod5GaussianSpatialTemporalColumns,map_add,map_smul,smul_eq_mul,rd]
  have left : Function.LeftInverse K F := by
    intro w
    have re: (r*w.2.1)/r=w.2.1:=by field_simp [r0]
    have tt: (K (F w)).1=w.1:=by
      change σ*r*(axisRead 0 (F w)-(a/r)*(axisRead 1 (F w)/r))=w.1
      rw [c0,c1,re,add_sub_cancel_right]
      field_simp [r0]
      linear_combination w.1*σ₂
    exact Prod.ext tt (Prod.ext ((congrArg (fun x:ℝ=>x/r) (c1 w)).trans re) (Prod.ext (c2 w) (c3 w)))
  have right : Function.RightInverse K F := by
    intro v
    ext i
    change axisRead i (F (K v))=axisRead i v
    fin_cases i
    · change axisRead 0 (F (K v))=axisRead 0 v
      rw [c0]
      dsimp only [K,Prod.fst,Prod.snd]
      calc
        _=σ^2*(axisRead 0 v-(a/r)*(axisRead 1 v/r))+(a/r)*(axisRead 1 v/r) := by
          field_simp [r0] <;> ring
        _=axisRead 0 v:=by rw [σ₂,one_mul]; ring
    · change axisRead 1 (F (K v))=axisRead 1 v
      rw [c1]
      dsimp only [K,Prod.fst,Prod.snd]
      field_simp [r0]
    · exact c2 (K v)
    · exact c3 (K v)
  exact ⟨left.injective,right.surjective⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_gaussian_power_clock_shear_has_an_exact_full_native_inverse