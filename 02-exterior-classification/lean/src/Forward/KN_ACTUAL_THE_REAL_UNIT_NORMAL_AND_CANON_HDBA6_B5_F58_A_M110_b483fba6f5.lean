import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_HORIZONTAL_CORRECTED_SHAPE_HAS_IDENTICALLY_THE_PHYSICAL_MEAN_CURVATURE_OF_THE_ORIGINAL_SPACELIKE_SECTION_IN_IT_H242003BACC_M104
import integration_tod3.RestActualHarmonicAdaptedTube
import integration_tod3.RestActualFoliationNormalAcceleration
import TOD2_NORM_ORIGINAL_GLOBAL_KILLING_SKEW_R2
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic ChartCovariance StationaryRicci SpinClifford
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
local notation "E" => SpaceTimeModel

theorem kn_actual_an_arbitrary_true_spacelike_section_future_unit_normal_and_its_positive_stationary_lapse_identically_equal_the_canonical_true_graph_lapse_and_the_pushforward_normal_in_every_one_of_its_genuine_charts
    (g G:Cov2) (f:E→E) (y:E) (η:E) (fd:DifferentiableAt ℝ f y)
    (atY:G y=actualCoordinatePull f g y) (conn:MetricConnectionAt G y) (lor:(G y).det<0)
    (sp:0<(restMassPhysicalSpatialBlock G y).det)
    (sym:∀u v,chartB g (f y) u v=chartB g (f y) v u):
    let L:=fderiv ℝ f y
    let ν:=restMassTrueGraphNormal G y
    let N:=restMassTrueGraphLapse G y
    let b:= -chartB g (f y) η (L (eAxis 0))
    chartB g (f y) η η= -1 → (∀i:Ix3,chartB g (f y) η (L (eAxis i.succ))=0) → 0<b →
      b=N ∧ ∀v:E,chartB g (f y) η v=chartB g (f y) (L ν) v:=by
  intro L ν N b unit per positive
  have dot(u v:E):chartB G y u v=chartB g (f y) (L u) (L v):=by
    let B:ChartBilinear:=(chartB g (f y)).bilinearComp L L
    apply norm_chartB_eq_bilinear_from_same_axes G y u v B
    intro i j
    rw [atY]
    exact actual_coordinatePull_chartB f g y fd i j
  obtain ⟨np,_,norm,low⟩:=rest_mass_true_graph_normal_really_future_and_unit G y conn lor sp
  have can(v:E):chartB g (f y) (L ν) (L v)= -N*v 0:=by
    rw [←dot]
    exact rest_mass_foliation_normal_covector_reads_time G (restMassTrueGraphNormal G) (restMassTrueGraphLapse G) y v low
  let a:E→L[ℝ]ℝ:=(chartB g (f y) η).comp L
  have row(v:E):chartB g (f y) η (L v)= -b*v 0:=by
    have zero(i:Ix3):a (eAxis i.succ)=0:=per i
    have q:a v=∑i:Ix4,v i*a (eAxis i):=by
      conv_lhs=>rw [←sum_smul_eAxis v]
      simp only [map_sum,map_smul,smul_eq_mul]
    change a v= -(-a (eAxis 0))*v 0
    rw [q,Fin.sum_univ_succ]
    simp [zero,mul_comm]
  have onto:Function.Surjective L:=rest_mass_actual_lorentz_pull_forces_actual_coordinate_surjectivity g G f y fd atY lor.ne
  have both(w:E):N*chartB g (f y) η w=b*chartB g (f y) (L ν) w:=by
    obtain ⟨v,rfl⟩:=onto w
    rw [row,can];ring
  have nn:chartB g (f y) (L ν) (L ν)= -1:=by rw [←dot];exact norm
  have a₁:=both η
  have a₂:=both (L ν)
  rw [unit,sym (L ν) η] at a₁
  rw [nn] at a₂
  have sq:b^2=N^2:=by
    calc b^2= -N*(b*chartB g (f y) η (L ν)):=by linear_combination b*a₂
         _=N^2:=by rw [←a₁];ring
  have same:b=N:=by nlinarith only [sq,positive,np]
  refine ⟨same,fun v=>?_⟩
  apply (mul_left_cancel₀ np.ne')
  simpa only [same] using both v
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_an_arbitrary_true_spacelike_section_future_unit_normal_and_its_positive_stationary_lapse_identically_equal_the_canonical_true_graph_lapse_and_the_pushforward_normal_in_every_one_of_its_genuine_charts
