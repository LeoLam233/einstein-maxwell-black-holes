import TOD4_TOD5_S1_ACTUAL_ONE_FINITE_NATIVE_BLEND_PICKS_ACCURACY_AFTER_THE_REAL_CONE_MARGINS_AND_FIXES_THE_OLD_ANNULUS
import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_LOCAL_SMOOTHING_ROOM_OWNS_ITS_CLOSED_HEIGHT_CLOCK_AND_GENUINE_PRODUCT_PRICES_R2
import TOD4_TOD5_S1_ACTUAL_THE_UNCHANGED_TRUE_NATIVE_PRODUCT_METRIC_RETAINS_BOTH_ACTUAL_PHYSICAL_SLOTS_AND_ITS_INVERSE_DERIVATIVE

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 5200000 in
/-- The cutoff has already spent at most half of the genuine
initial product width. The remaining half is now a physical
receiving tube centered at the same moved scalar. Its metric,
vertical, orientation and symmetry are literal original
prices; only the partition and transported donor prices are
new. -/
theorem actualS1_one_old_priced_physical_room_owns_its_new_blend_price_at_the_same_moved_graph
    {Y : Type*} [TopologicalSpace Y] (O : Set Y) (f : Y→ℝ)
    (e : OpenPartialHomeomorph Y SpaceModel) (K Y₀ V : Set SpaceModel)
    (KT : K⊆e.target) (KO : MapsTo e.symm K O) (KY : K⊆Y₀)
    (u : SpaceModel→ℝ) (τ : ActualS1NativeProductModel→ℝ)
    (g : ActualS1NativeProductModel→ActualS1NativeProductMetric)
    (Q : Set ActualS1NativeProductModel) (R : ActualS1NativePreSmoothingRoom u τ g Y₀ V Q)
    (same : ∀ x∈K, |f (e.symm x)-u x|≤R.tube/2)
    (m w : ℝ) (mp : 0<m) (wp : 0≤w) :
    ∃ B : ActualS1ReceivingPhysicalBlendRoom O f,
      B.e=e∧B.K=K∧B.g=g∧B.room=Q∧
      B.price.tube=R.tube/2∧B.price.margin=m∧B.price.weights=w∧
      B.price.metric=R.C∧B.price.orientation=R.κ := by
  let ν := (R.C:ℝ)/(2*R.κ)
  have D : 0<2*R.κ := by linarith only [R.κ_pos]
  let p : ActualS1NativeBlendPrice :=
    ⟨R.tube/2,m,R.κ,ν,w,R.C,half_pos R.tube_pos,mp,R.κ_pos,
      div_nonneg R.C.property D.le,wp⟩
  have B : ∀ x∈K,∀ t,|t-f (e.symm x)|≤p.tube→(t,x)∈Q := by
    intro x X t F
    have b := same x X
    have c : |t-f (e.symm x)|≤R.tube/2 := F
    exact R.buffer x (KY X) t ((abs_sub_le t (f (e.symm x)) (u x)).trans (by linarith only [b,c]))
  have paid : (R.C:ℝ)≤2*ν*R.κ := by
    have eq := div_mul_cancel₀ (R.C:ℝ) D.ne'
    change ν*(2*R.κ)=(R.C:ℝ) at eq
    nlinarith only [eq]
  let P : ActualS1ReceivingPhysicalBlendRoom O f :=
    ⟨e,K,KT,KO,p,Q,g,R.metricLip,B,paid,
      fun q Z=>⟨R.vertical q Z,fun v=>R.symmetric q Z (1,0) v⟩,by
        simpa only [p,neg_mul] using R.futureCone⟩
  exact ⟨P,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_one_old_priced_physical_room_owns_its_new_blend_price_at_the_same_moved_graph
