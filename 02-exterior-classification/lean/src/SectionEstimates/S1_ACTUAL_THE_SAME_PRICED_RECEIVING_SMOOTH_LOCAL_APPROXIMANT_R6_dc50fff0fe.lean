import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_LOCAL_SMOOTHING_ROOM_OWNS_ITS_CLOSED_HEIGHT_CLOCK_AND_GENUINE_PRODUCT_PRICES_R2
import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_MOVED_HEIGHT_PAYS_ARBITRARILY_ACCURATE_NATIVE_SMOOTHING_IN_ITS_OWN_ORIGINAL_CONE_R11
import TOD4_TOD5_S1_ACTUAL_THE_UNCHANGED_TRUE_NATIVE_PRODUCT_METRIC_RETAINS_BOTH_ACTUAL_PHYSICAL_SLOTS_AND_ITS_INVERSE_DERIVATIVE
namespace EMClassification.Tod4
open Set Filter Function Topology Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 9500000 in
/-- Once the same true native deformation has spent at most
half its physical clock tube, there is room for genuine inward
smoothing. The compact receiver and open donors keep the old
weak sheet's metric; there is no separate price assumed for
the approximating smooth sheet, or for any artificial
extension through the original null boundary. -/
theorem actualS1_same_priced_native_room_produces_a_smooth_inward_approximation_of_its_actual_deformed_height
    (u w : SpaceModel→ℝ) (τ : ActualS1NativeProductModel→ℝ)
    (g : ActualS1NativeProductModel→ActualS1NativeProductMetric)
    (Y Yplus : Set SpaceModel) (Q : Set ActualS1NativeProductModel)
    (R : ActualS1NativePreSmoothingRoom u τ g Y Yplus Q)
    (V K : Set SpaceModel) (Vo : IsOpen V) (VC : IsCompact (closure V))
    (KV : K⊆closure V) (CY : closure V⊆Y)
    (d : SpaceModel) (ε₀ : ℝ) (eps : 0<ε₀)
    (fit : ∀ ε∈Ioo (0:ℝ) ε₀,∀ x∈K,∀ y : SpaceModel,‖y‖≤ε→x+ε•d-y∈V)
    (L : NNReal) (Lip : LipschitzOnWith L w Y)
    (move : ∀ x∈Y,|w x-u x|≤R.tube/2)
    (m : ℝ) (m₀ : 0<m)
    (wV : ∀ᵐ y ∂(volume : Measure SpaceModel).restrict V,
      ∀ v : ActualS1NativeProductModel,g (w y,y) v v≤0→g (w y,y) v (1,0)<0→
        m*‖v‖≤v.1-fderiv ℝ w y v.2) :
    ∀ a>0,∃ s : SpaceModel→ℝ,ContDiff ℝ ∞ s∧
      ∀ x∈K,|s x-w x|<a∧(s x,x)∈Q∧
        ∀ v : ActualS1NativeProductModel,‖v‖=1→g (s x,x) v v≤0→g (s x,x) v (1,0)≤0→
          m/4≤v.1-fderiv ℝ s x v.2 := by
  intro a a₀
  let ν := (R.C:ℝ)/(2*R.κ)
  have ν₀ : 0≤ν := div_nonneg R.C.property (by linarith only [R.κ_pos])
  have pay : (R.C:ℝ)≤2*ν*R.κ := by
    have eq := div_mul_cancel₀ (R.C:ℝ) (show (2:ℝ)*R.κ≠0 by linarith only [R.κ_pos])
    dsimp [ν]
    nlinarith only [eq]
  obtain ⟨M,MB⟩ := VC.exists_bound_of_continuousOn ((Lip.mono CY).continuousOn)
  have bound (x : SpaceModel) (X : x∈closure V) : |w x|≤|M| :=
    (show |w x|≤M from MB x X).trans (le_abs_self _)
  have buffer (x : SpaceModel) (X : x∈K) (t : ℝ) (T : |t-w x|≤R.tube/2) :
      (t,x)∈Q := by
    have XY := CY (KV X)
    apply R.buffer x XY t
    exact (abs_sub_le t (w x) (u x)).trans (by linarith only [T,move x XY])
  have mV : ∀ᵐ y ∂(volume : Measure SpaceModel).restrict V,
      (w y,y)∈Q∧g (w y,y) (1,0) (1,0)≤0 ∧
      (∀ v,g (w y,y) (1,0) v=g (w y,y) v (1,0))∧
      ∀ v : ActualS1NativeProductModel,g (w y,y) v v≤0→g (w y,y) v (1,0)<0→
        m*‖v‖≤v.1-fderiv ℝ w y v.2 := by
    filter_upwards [ae_restrict_mem Vo.measurableSet,wV] with y VY' W
    have Z := CY (subset_closure VY')
    have Q' := R.buffer y Z (w y) ((move y Z).trans (half_lt_self R.tube_pos).le)
    exact ⟨Q',R.vertical _ Q',fun v=>R.symmetric _ Q' (1,0) v,W⟩
  obtain ⟨ε,φ,U,_,_,_,smooth,prices⟩ :=
    actualS1_the_same_moved_weak_height_produces_one_genuine_smooth_inward_average_with_its_original_strict_cone_margin
      V K Y Vo KV (subset_closure.trans CY) w d ε₀ (|M|) (R.tube/2) a eps (abs_nonneg _) (half_pos R.tube_pos) a₀
      (Lip.mono CY) bound fit Q g R.metricLip m R.κ ν m₀ R.κ_pos ν₀ pay buffer (by simpa only [neg_mul] using R.futureCone) mV
  exact ⟨actualS1NativeShiftAverage U (φ.normed (volume : Measure SpaceModel)) (ε•d),
    smooth,fun x X=>(prices x X).2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_priced_native_room_produces_a_smooth_inward_approximation_of_its_actual_deformed_height
