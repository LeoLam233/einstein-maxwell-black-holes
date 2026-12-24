import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_LOCAL_SMOOTHING_ROOM_OWNS_ITS_CLOSED_HEIGHT_CLOCK_AND_GENUINE_PRODUCT_PRICES_R2
import TOD4_TOD5_S1_ACTUAL_ONE_COMMON_DEFORMATION_OF_THE_FINITE_TRUE_ROOMS_PAYS_ALMOST_EVERYWHERE_FULL_MOVED_DUAL_CONES_R3
import TOD4_TOD5_S1_ACTUAL_THE_UNCHANGED_TRUE_NATIVE_PRODUCT_METRIC_RETAINS_BOTH_ACTUAL_PHYSICAL_SLOTS_AND_ITS_INVERSE_DERIVATIVE
namespace EMClassification.Tod4
open Set Filter Function Topology Metric MeasureTheory WedgeEdge
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 8500000 in
/-- Take the different genuine cone and clock prices from the
already constructed finite receiving rooms. One numerical
choice works simultaneously and spends at most half of each
actual tube, leaving room for the subsequent arbitrarily
accurate native mollification. -/
theorem actualS1_the_same_finite_true_native_presmoothing_rooms_supply_one_common_moved_conormal_and_retain_half_each_clock_tube
    {I : Type*} [Fintype I]
    (Y Yplus : I→Set SpaceModel) (K : I→Set ActualS1NativeProductModel)
    (u : I→SpaceModel→ℝ) (τ : I→ActualS1NativeProductModel→ℝ)
    (g : I→ActualS1NativeProductModel→ActualS1NativeProductMetric)
    (R : ∀ i,ActualS1NativePreSmoothingRoom (u i) (τ i) (g i) (Y i) (Yplus i) (K i)) :
    ∃ a>0,∃ ε₀>0,∃ c>0,∀ ε∈Ioo (0:ℝ) ε₀,∀ i,
      let h := originalTemporalHeightDeformation (u i) (τ i) a ε
      (∀ x∈Y i,|h x-u i x|≤(R i).tube/2 ∧ (h x,x)∈K i) ∧
      ∀ᵐ x ∂(volume : Measure SpaceModel).restrict (Yplus i),
        x∈Y i ∧ DifferentiableAt ℝ h x ∧
        ∀ v : ActualS1NativeProductModel,g i (h x,x) v v≤0→g i (h x,x) v (1,0)<0→
          (ε*a*c/4)*‖v‖≤v.1-fderiv ℝ h x v.2 := by
  exact actualS1_one_given_finite_family_of_true_old_rooms_gets_its_common_sinh_movement_and_ae_full_conormal_price
    Y Yplus K u τ g (fun i=>(R i).C) (fun i=>(R i).c) (fun i=>(R i).κ) (fun i=>(R i).tube/2)
    (fun i=>(R i).clockColumn) (fun i=>(R i).value)
    (fun i=>(R i).c_pos) (fun i=>(R i).κ_pos) (fun i=>half_pos (R i).tube_pos)
    (fun i=>(R i).metricLip)
    (fun i x X t T=>(R i).buffer x X t (T.trans (half_lt_self (R i).tube_pos).le))
    (fun i=>(R i).vertical) (fun i=>(R i).symmetric) (fun i=>(R i).futureCone)
    (fun i=>(R i).second) (fun i=>(R i).weak)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_same_finite_true_native_presmoothing_rooms_supply_one_common_moved_conormal_and_retain_half_each_clock_tube
