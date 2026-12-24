import C30RTod5TheSameTrueTimelikeVerticalOfTheOriginalExtremeMetricMakesItsPhysicalConormalPressureConcaveAtEveryMeasuredSlopeR2
import C30RTod5OnEachTrueConvexBufferedExtremeRoomTheActualPressureAtAnyBoundedSlopeHasOneUniformPhysicalEventLipschitzPrice
import C30RTod5TheTwoActualPhysicalStateMapsOfTheOldFullJetHaveTheirExactCoordinateDerivativeAndMeasuredOperatorNormsR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "J" => ActualGraphFullJet

/-- A short chord of two genuine full jets stays in the same physical
event window. Compare each endpoint slope at its *actual* intermediate
event, then use concavity furnished by the same genuine Lorentz
vertical. This is precisely the positive-pressure chord needed by
the real nonautonomous difference-quotient estimate. -/
theorem c30rTod5_each_measured_short_physical_full_jet_chord_preserves_half_the_original_pressure_floor_and_its_actual_bounded_slopes
    (G:Cov2)(K:Set E)(Kv:Convex ℝ K)
    (R m:ℝ)(mp:0<m)(C:NNReal)
    (price:∀p:V,‖p‖≤R→LipschitzOnWith C (fun z=>c30rTod5OwnMatrixConormalPressure (G z,p)) K)
    (lor:∀z∈K,IsUnit (G z).det ∧ G z 0 0<0 ∧
      ∃L:E≃L[ℝ]E,∀x y,actualFillingPair4 (G z) x y=graphMinkowskiPair (L x) (L y))
    (u v:J)(t:ℝ)(tp:0≤t)(t1:t≤1):
    let e:=actualGraphNativeFullJetEvent;
    let q:=(1-t)•u+t•v;
    e u∈K→e v∈K→‖u.2.2‖≤R→‖v.2.2‖≤R→
    m≤actualGraphNativeFullJetPressure G u→m≤actualGraphNativeFullJetPressure G v→
    (C:ℝ)*dist (e u) (e v)≤m/2→
    e q∈K ∧ ‖q.2.2‖≤R ∧ m/2≤actualGraphNativeFullJetPressure G q:=by
  intro e q uk vk ub vb up vp small
  let L:=c30rTod5FullPhysicalEventCLM
  let Q:=c30rTod5FullPhysicalSlopeCLM
  have event:e q=(1-t)•e u+t•e v:=by
    change L ((1-t)•u+t•v)=(1-t)•L u+t•L v
    rw [map_add,map_smul,map_smul]
  have pp:q.2.2=(1-t)•u.2.2+t•v.2.2:=by
    change Q ((1-t)•u+t•v)=(1-t)•Q u+t•Q v
    rw [map_add,map_smul,map_smul]
  have eqK:e q∈K:=event.symm ▸ Kv uk vk (sub_nonneg.mpr t1) tp (by ring)
  have qB:‖q.2.2‖≤R:=by
    rw [pp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr t1),abs_of_nonneg tp]
    exact (add_le_add (mul_le_mul_of_nonneg_left ub (sub_nonneg.mpr t1))
      (mul_le_mul_of_nonneg_left vb tp)).trans_eq (by ring)
  have d₀: e q-e u=t•(e v-e u):=by
    rw [event,sub_smul,one_smul,smul_sub]
    abel
  have d₁: e q-e v=(1-t)•(e u-e v):=by
    have d:(1-t)•e v=e v-t•e v:=by rw [sub_smul,one_smul]
    rw [event,smul_sub,d]
    abel
  have b₀:dist (e q) (e u)≤dist (e u) (e v):=by
    rw [dist_comm (e u) (e v),dist_eq_norm,dist_eq_norm,d₀,norm_smul,Real.norm_eq_abs,abs_of_nonneg tp]
    exact (mul_le_mul_of_nonneg_right t1 (norm_nonneg _)).trans_eq (one_mul _)
  have b₁:dist (e q) (e v)≤dist (e u) (e v):=by
    rw [dist_eq_norm,dist_eq_norm,d₁,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t1)]
    exact (mul_le_mul_of_nonneg_right (by linarith only [tp] : 1-t≤1) (norm_nonneg _)).trans_eq (one_mul _)
  let P(z:E)(p:V):ℝ:=c30rTod5OwnMatrixConormalPressure (G z,p)
  have R₀:|P (e q) u.2.2-P (e u) u.2.2|≤m/2:=by
    have z:dist (P (e q) u.2.2) (P (e u) u.2.2)≤(C:ℝ)*dist (e q) (e u):=
      (price u.2.2 ub).dist_le_mul (e q) eqK (e u) uk
    rw [Real.dist_eq] at z
    exact z.trans ((mul_le_mul_of_nonneg_left b₀ C.coe_nonneg).trans small)
  have R₁:|P (e q) v.2.2-P (e v) v.2.2|≤m/2:=by
    have z:dist (P (e q) v.2.2) (P (e v) v.2.2)≤(C:ℝ)*dist (e q) (e v):=
      (price v.2.2 vb).dist_le_mul (e q) eqK (e v) vk
    rw [Real.dist_eq] at z
    exact z.trans ((mul_le_mul_of_nonneg_left b₁ C.coe_nonneg).trans small)
  have a₀:m/2≤P (e q) u.2.2:=by
    have old:m≤P (e u) u.2.2:=up
    linarith only [(abs_le.mp R₀).1,old]
  have a₁:m/2≤P (e q) v.2.2:=by
    have old:m≤P (e v) v.2.2:=vp
    linarith only [(abs_le.mp R₁).1,old]
  obtain ⟨au,atime,alor⟩:=lor (e q) eqK
  have cc:=c30rTod5_the_actual_metric_time_leg_and_original_lorentz_frame_pay_concavity_of_its_own_native_pressure_for_all_slope_chords
    (G (e q)) au atime alor v.2.2 u.2.2 t tp t1
  refine ⟨eqK,qB,?_⟩
  change m/2≤P (e q) q.2.2
  rw [pp,add_comm]
  calc
    m/2=t*(m/2)+(1-t)*(m/2):=by ring
    _≤t*P (e q) v.2.2+(1-t)*P (e q) u.2.2:=
      add_le_add (mul_le_mul_of_nonneg_left a₁ tp) (mul_le_mul_of_nonneg_left a₀ (sub_nonneg.mpr t1))
    _≤_:=cc

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_measured_short_physical_full_jet_chord_preserves_half_the_original_pressure_floor_and_its_actual_bounded_slopes
