import TOD2_REALIZATION_MP_ACTUAL_SIGNED_Q_CHART_PHYSICAL_ROWS_R2

/-! The true positive-latitude angular parameterization and every
actual tangent column are analytic away from the two physical poles. -/
namespace EMClassification.MPCenters
open Set Function Matrix KNConverse
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
local notation "E" => SpaceTimeModel
local notation "V" => KNModelVelocity

def mpActualThreeScalarAssembly : (ℝ×ℝ×ℝ)→L[ℝ]Spatial :=
  let A:=ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)
  let B:=ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)
  ContinuousLinearMap.pi ![A,(ContinuousLinearMap.fst ℝ ℝ ℝ).comp B,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp B]

theorem mp_actual_analytic_dispatch_three_coordinate_functions
    (z:E) (f g h:E→ℝ) (F:AnalyticAt ℝ f z) (G:AnalyticAt ℝ g z) (H:AnalyticAt ℝ h z) :
    AnalyticAt ℝ (fun y=>![f y,g y,h y]) z := by
  have e : (fun y:E=>mpActualThreeScalarAssembly (f y,g y,h y))=(fun y:E=>![f y,g y,h y]) := by
    funext y j
    fin_cases j <;> rfl
  rw [←e]
  exact (mpActualThreeScalarAssembly.analyticAt (f z,g z,h z)).comp (f:=fun y:E=>(f y,g y,h y)) (F.prod (G.prod H))

theorem mp_actual_signed_Q_frame_base_and_all_columns_analytic
    (z:E) (Q:axisRead 2 z∈Ioo (-1:ℝ) 1) :
    AnalyticAt ℝ mpActualSignedQPoint z ∧ ∀u:E,AnalyticAt ℝ (fun y=>mpActualSignedQColumn y u) z := by
  let q:=axisRead 2
  let φ:=axisRead 3
  let R:=fun y:E=>knActualPositiveLatRadius (q y)
  have qA : AnalyticAt ℝ q z:=(axisRead 2).analyticAt z
  have φA : AnalyticAt ℝ φ z:=(axisRead 3).analyticAt z
  have c : AnalyticAt ℝ (fun y=>Real.cos (φ y)) z := Real.analyticAt_cos.comp φA
  have s : AnalyticAt ℝ (fun y=>Real.sin (φ y)) z := Real.analyticAt_sin.comp φA
  have R0 : 0<R z := (kn_original_positive_latitude_radius_and_unit (q z) (φ z) Q).1
  have p : 0<1-(q z)^2 := by
    rw [←(kn_original_positive_latitude_radius_and_unit (q z) (φ z) Q).2.1]
    exact pow_pos R0 2
  have B : AnalyticAt ℝ (fun y=>1-(q y)^2) z := analyticAt_const.sub (qA.pow 2)
  have RA : AnalyticAt ℝ R z := (norm_real_analytic_positive_sqrt _ p).comp (f:=fun y:E=>1-(q y)^2) B
  constructor
  · change AnalyticAt ℝ (fun y=>(axisRead 1 y,
      ![R y*Real.cos (φ y),R y*Real.sin (φ y),-q y])) z
    exact ((axisRead 1).analyticAt z).prod
      (mp_actual_analytic_dispatch_three_coordinate_functions z _ _ _ (RA.mul c) (RA.mul s) qA.neg)
  · intro u
    let a:=axisRead 2 u
    let b:=axisRead 3 u
    have C : AnalyticAt ℝ (fun y=> -q y/R y) z := qA.neg.div RA R0.ne'
    change AnalyticAt ℝ (fun y=>((axisRead 0 u,axisRead 1 u),
      ![(-q y/R y)*Real.cos (φ y)*a-R y*Real.sin (φ y)*b,
        (-q y/R y)*Real.sin (φ y)*a+R y*Real.cos (φ y)*b,-a])) z
    exact analyticAt_const.prod (mp_actual_analytic_dispatch_three_coordinate_functions z _ _ _
      (((C.mul c).mul analyticAt_const).sub ((RA.mul s).mul analyticAt_const))
      (((C.mul s).mul analyticAt_const).add ((RA.mul c).mul analyticAt_const)) analyticAt_const)

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_analytic_dispatch_three_coordinate_functions
#print axioms EMClassification.MPCenters.mp_actual_signed_Q_frame_base_and_all_columns_analytic
