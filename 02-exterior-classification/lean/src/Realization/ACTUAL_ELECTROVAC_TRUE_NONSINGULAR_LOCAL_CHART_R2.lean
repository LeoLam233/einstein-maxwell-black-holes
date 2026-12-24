import TOD2_REALIZATION_ACTUAL_ELECTROVAC_ANY_SIGN_WRITTEN_COVARIANCE
import TOD2_REALIZATION_ORIGINAL_PHYSICAL_EQUATION_CONTINUITY_R4

/-! A nonzero true written differential at one point supplies its
own coherent local orientation. No global sign choice is required
to transport the physical Einstein-Maxwell equations. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter Function ConverseGlue
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
local notation "E" => SpaceTimeModel

theorem actual_EinsteinMaxwell_pull_from_nonsingular_true_local_chart
    (g F : Cov2) (f:E→E) (V Ω:Set E)
    (v:IsOpen V) (o:IsOpen Ω) (Df:ContDiffOn ℝ ∞ f V)
    (map:MapsTo f V Ω)
    (G:∀i j,ContDiffOn ℝ ∞ (fun x=>g x i j) Ω)
    (A:∀i j,ContDiffOn ℝ ∞ (fun x=>F x i j) Ω)
    (sym:∀x,(g x).transpose=g x) (alt:∀x∈Ω,(F x).transpose= -F x)
    (neg:∀x∈Ω,(g x).det<0) (Eeq:∀x∈Ω,EinsteinMaxwellAt g F x)
    (x:E) (X:x∈V) (J0:(actualChartJacobian f x).det≠0) :
    EinsteinMaxwellAt (actualCoordinatePull f g) (actualCoordinatePull f F) x := by
  let J:=actualChartJacobian f
  have hd := (Df x X).contDiffAt (v.mem_nhds X)
  have Dj (i j:Ix4) : ContDiffAt ℝ ∞ (fun y=>J y i j) x :=
    converse_actual_chart_partial_smooth (fun z=>f z i) x
      ((axisRead i).contDiff.contDiffAt.comp x hd) j
  have C : ContinuousAt (fun y=>(J y).det) x:=
    (converse_actual_full_matrix_det_smooth J x Dj).continuousAt
  have pick : ∃s:ℝ,(s=1∨s= -1)∧0<s*(J x).det := by
    rcases lt_or_gt_of_ne J0 with N|P
    · exact ⟨-1,Or.inr rfl,by simpa only [neg_one_mul] using neg_pos.mpr N⟩
    · exact ⟨1,Or.inl rfl,by simpa only [one_mul] using P⟩
  obtain ⟨s,sgn,S⟩:=pick
  have vN : ∀ᶠ y in 𝓝 x,y∈V := v.mem_nhds X
  have W : ∀ᶠ y in 𝓝 x,y∈V∧0<s*(J y).det :=
    vN.and ((continuousAt_const.mul C).eventually (Ioi_mem_nhds S))
  obtain ⟨r,R,Vb⟩:=Metric.mem_nhds_iff.mp W
  let U:=Metric.ball x r
  have M : U⊆V := fun y h=>(Vb h).1
  have N (y:E) (h:y∈U) : 0<s*(actualChartJacobian f y).det := (Vb h).2
  exact actual_EinsteinMaxwell_pull_written_chart_of_fixed_true_sign g F f U Ω
    Metric.isOpen_ball o (Df.mono M) (fun y h=>map (M h)) s sgn N
    G A sym alt neg Eeq x (Metric.mem_ball_self R)

end
end EMClassification.Tod3.ChartCovariance
#print axioms EMClassification.Tod3.ChartCovariance.actual_EinsteinMaxwell_pull_from_nonsingular_true_local_chart
