import C30RTod5EveryShortActualExtremeFullJetChordKeepsTheSamePhysicalPositivePressureWhenBothOriginalEndpointsPayItsOwnFloorR2
import C30RTod5TheActualBufferedPressureChambersOfTheSameExtremeMetricPayAllMeasuredFluxSourceAndUniformEllipticityInputsOfTheNativeIndexedEstimate

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix ContinuousLinearMap Metric
open Tod3.SpinClifford Tod3.SpinWeak Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "J" => ActualGraphFullJet

private theorem tod5_the_true_full_jet_event_distance_on_the_same_graph_is_paid_by_its_actual_lipschitz_height
    (u:V→ℝ)(L:NNReal)(h:LipschitzWith L u)(x y:V):
    dist (actualGraphNativeFullJetEvent (actualGraphFullJetDisplay u x))
      (actualGraphNativeFullJetEvent (actualGraphFullJetDisplay u y))≤
      ‖actualAxisRepack.symm.toContinuousLinearMap‖*((L:ℝ)+1)*dist x y:=by
  let X:=actualAxisRepack.symm.toContinuousLinearMap
  have d0:=h.dist_le_mul x y
  rw [Real.dist_eq,dist_eq_norm] at d0
  change dist (X (u x,x)) (X (u y,y))≤‖X‖*((L:ℝ)+1)*dist x y
  rw [dist_eq_norm,←map_sub,dist_eq_norm]
  refine (X.le_opNorm _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change max |u x-u y| ‖x-y‖≤((L:ℝ)+1)*‖x-y‖
  have a:(L:ℝ)≤(L:ℝ)+1:=le_add_of_nonneg_right zero_le_one
  have b:(1:ℝ)≤(L:ℝ)+1:=le_add_of_nonneg_left L.coe_nonneg
  have c:‖x-y‖≤((L:ℝ)+1)*‖x-y‖:=by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right b (norm_nonneg (x-y)))
  exact max_le (d0.trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))) c

/-- In a real buffered chart every short difference quotient takes
its two endpoints from the *same* actual old graph. The physical
event distance is paid by that graph's true Lipschitz slope. Its
literal Lorentz pressure on the entire chord stays above the same
half-floor, uniformly for all original scales. -/
theorem c30rTod5_all_original_small_extreme_difference_quotients_take_their_chords_in_one_genuine_positive_pressure_chamber_of_the_same_graph
    {I:Type*}(F:Set I)(G:I→Cov2)(u:I→V→ℝ)(L C:NNReal)(lip:∀a∈F,LipschitzWith L (u a))
    (K:Set E)(Kv:Convex ℝ K)(z:V)(d R m:ℝ)(dp:0<d)(mp:0<m)
    (price:∀a∈F,∀p:V,‖p‖≤R→
      LipschitzOnWith C (fun x=>c30rTod5OwnMatrixConormalPressure (G a x,p)) K)
    (lor:∀a∈F,∀x∈K,IsUnit (G a x).det ∧ G a x 0 0<0 ∧
      ∃L:E≃L[ℝ]E,∀v w,actualFillingPair4 (G a x) v w=graphMinkowskiPair (L v) (L w))
    (inK:∀a∈F,∀x∈closedBall z d,
      actualGraphFullJetDisplay (u a) x∈c30rTod5MeasuredPhysicalPressureChamber (G a) K R m):
    ∃r>0,r≤1 ∧ 3*r<d ∧
      ∀a∈F,∀k:Ix3,∀h:ℝ,0<abs h→abs h<r→
        ∀ᵐ x ∂(volume:Measure V),x∈closedBall z (2*r)→
          ∀t∈Icc (0:ℝ) 1,actualGraphOriginalChord (u a) (endUnitAxis k) h x t∈
            c30rTod5MeasuredPhysicalPressureChamber (G a) K R (m/2):=by
  let B:=‖actualAxisRepack.symm.toContinuousLinearMap‖*((L:ℝ)+1)
  have B0:0≤B:=mul_nonneg (norm_nonneg _) (add_nonneg L.coe_nonneg zero_le_one)
  let D:=(C:ℝ)*B
  have D0:0≤D:=mul_nonneg C.coe_nonneg B0
  let r:=min 1 (min (d/4) (m/(4*(D+1))))
  have rp:0<r:=lt_min zero_lt_one (lt_min (by positivity) (div_pos mp (by positivity)))
  have rd:r≤d/4:=(min_le_right _ _).trans (min_le_left _ _)
  have rm:r≤m/(4*(D+1)):=(min_le_right _ _).trans (min_le_right _ _)
  have three:3*r<d:=by linarith only [rd,dp]
  refine ⟨r,rp,min_le_left _ _,three,?_⟩
  intro a ha i η ηp ηr
  apply Eventually.of_forall
  intro x hx t ht
  let y:=x+η•endUnitAxis i
  have ax:‖endUnitAxis i‖=1:=by
    rw [endUnitAxis_basis]
    exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i
  have dy:dist x y=|η|:=by
    rw [dist_comm x y,dist_eq_norm]
    change ‖x+η•endUnitAxis i-x‖=_
    rw [show x+η•endUnitAxis i-x=η•endUnitAxis i by abel,norm_smul,Real.norm_eq_abs,ax,mul_one]
  have xd:x∈closedBall z d:=closedBall_subset_closedBall (by linarith only [rp,three]) hx
  have yd:y∈closedBall z d:=by
    rw [mem_closedBall]
    have dx:=mem_closedBall.mp hx
    have hzy:dist y z≤dist y x+dist x z:=dist_triangle y x z
    rw [dist_comm y x,dy] at hzy
    linarith only [hzy,dx,ηr,three]
  let u₀:=actualGraphFullJetDisplay (u a) x
  let u₁:=actualGraphFullJetDisplay (u a) y
  have tx:=inK a ha x xd
  have ty:=inK a ha y yd
  have reach:(C:ℝ)*dist (actualGraphNativeFullJetEvent u₀) (actualGraphNativeFullJetEvent u₁)≤m/2:=by
    have h:=tod5_the_true_full_jet_event_distance_on_the_same_graph_is_paid_by_its_actual_lipschitz_height (u a) L (lip a ha) x y
    change dist (actualGraphNativeFullJetEvent u₀) (actualGraphNativeFullJetEvent u₁)≤B*dist x y at h
    rw [dy] at h
    calc
      _≤(C:ℝ)*(B*|η|):=mul_le_mul_of_nonneg_left h C.coe_nonneg
      _=D*|η|:=by dsimp only [D];ring
      _≤(D+1)*r:=mul_le_mul (le_add_of_nonneg_right zero_le_one) ηr.le (abs_nonneg _) (by positivity)
      _≤(D+1)*(m/(4*(D+1))):=mul_le_mul_of_nonneg_left rm (by positivity)
      _=m/4:=by field_simp [show D+1≠0 by positivity] <;> ring
      _≤m/2:=by linarith only [mp]
  have r:=c30rTod5_each_measured_short_physical_full_jet_chord_preserves_half_the_original_pressure_floor_and_its_actual_bounded_slopes
    (G a) K Kv R m mp C (price a ha) (lor a ha) u₀ u₁ t ht.1 ht.2 tx.1 ty.1 tx.2.1 ty.2.1 tx.2.2 ty.2.2 reach
  exact r

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_all_original_small_extreme_difference_quotients_take_their_chords_in_one_genuine_positive_pressure_chamber_of_the_same_graph
