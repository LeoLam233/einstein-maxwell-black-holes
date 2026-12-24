import C30RTod5TheOriginalInnerClockInversePriceSurvivesItsTrueScaledPhysicalCoframeR3
import C30RTod5TheSamePhysicalDegenerateStationaryMetricSuppliesItsExactDensityAndBothNativeConormalColumnsR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

/-- For the true compact degenerate near-horizon model, the co-rotating
unit-radius inverse time square is precisely -1/Γ including all actual
angular shifts. A true scaled Gram and clock covector approaching that
model pay a uniform absolute negative margin. This is the price of
the original physical time on the late transformed switch collars,
not a consequence of a time-direction vector being timelike. -/
theorem c30rTod5_the_actual_degenerate_normalized_clock_model_forces_its_same_original_inverse_time_to_diverge
    {Y X : Type*} [TopologicalSpace Y] (K : Set Y) (KC : IsCompact K)
    (Γ : Y → ℝ) (γ : Y → Matrix (Fin 2) (Fin 2) ℝ) (W A : Y → Fin 2 → ℝ)
    (ΓC : ContinuousOn Γ K) (γC : ContinuousOn γ K)
    (WC : ContinuousOn W K) (AC : ContinuousOn A K)
    (Γp : ∀ y∈K,0<Γ y) (γp : ∀ y∈K,0<(γ y).det)
    (l : Filter X) (g G J : X → Matrix Ix4 Ix4 ℝ) (r : X → ℝ)
    (zero : Tendsto r l (𝓝 0)) (pos : ∀ᶠ x in l,0<r x)
    (field : ∀ᶠ x in l,IsUnit (g x).det ∧ IsUnit (G x).det ∧ IsUnit (J x).det ∧
      G x=(J x).transpose*g x*J x)
    (approx : ∀ ε>0,∀ᶠ x in l,∃ y∈K,
      dist (G x,r x • ((J x).transpose *ᵥ stationTime))
        (c30rTod5DegenerateStationaryPhysicalMatrix (Γ y) 1 (γ y) (W y) (A y),stationTime)<ε) :
    Tendsto (fun x => ((g x)⁻¹) 0 0) l atBot := by
  let M (y : Y) := c30rTod5DegenerateStationaryPhysicalMatrix (Γ y) 1 (γ y) (W y) (A y)
  let P (y : Y) : C30RTod5ActualClockPair := (M y,stationTime)
  have D : ContinuousOn (fun y => c30rTod5DegenerateStationaryDiagonal (Γ y) 1 (γ y)) K := by
    refine continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (fun j => ?_))
    fin_cases i <;> fin_cases j <;>
      simp [c30rTod5DegenerateStationaryDiagonal,ΓC,γC] <;> fun_prop
  have B : ContinuousOn (fun y => c30rTod5DegenerateStationaryShear 1 (W y) (A y)) K := by
    refine continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (fun j => ?_))
    fin_cases i <;> fin_cases j <;>
      simp [c30rTod5DegenerateStationaryShear,WC,AC] <;> fun_prop
  have BT : ContinuousOn (fun y => (c30rTod5DegenerateStationaryShear 1 (W y) (A y)).transpose) K := by
    refine continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (fun j => ?_))
    change ContinuousOn (fun y => (c30rTod5DegenerateStationaryShear 1 (W y) (A y)) j i) K
    exact ((continuousOn_pi.mp ((continuousOn_pi.mp B) j)) i)
  have MC : ContinuousOn M K := by
    change ContinuousOn (fun y => (c30rTod5DegenerateStationaryShear 1 (W y) (A y)).transpose *
      c30rTod5DegenerateStationaryDiagonal (Γ y) 1 (γ y) *
      c30rTod5DegenerateStationaryShear 1 (W y) (A y)) K
    fun_prop
  have PC : ContinuousOn P K := MC.prodMk continuousOn_const
  have clock (N : Matrix Ix4 Ix4 ℝ) :
      c30rTod5ActualClockDualSquare N stationTime=(N⁻¹) 0 0 := by
    unfold c30rTod5ActualClockDualSquare frameTwoEval
    simp only [Matrix.mulVec,dotProduct,stationTime,Fin.sum_univ_succ,Fin.succ_ne_zero,ite_true,ite_false,
       zero_mul,mul_zero,one_mul,mul_one,Finset.sum_const_zero,add_zero]
  have good (y : Y) (Y₀ : y∈K) :
      (P y).1.det<0 ∧ c30rTod5ActualClockDualSquare (P y).1 (P y).2<0 := by
    obtain ⟨d,_,column,_⟩ :=
      c30rTod5_the_same_degenerate_stationary_matrix_has_its_true_volume_and_exact_time_and_radial_inverse_columns
        (Γ y) 1 (γ y) (W y) (A y) (Γp y Y₀) zero_lt_one (γp y Y₀)
    have rd : (M y).det= -(Γ y)^2*(γ y).det := d
    have rc : ((M y)⁻¹) 0 0 = (-1:ℝ)/(Γ y) := by
      simpa [M] using column 0
    change (M y).det<0 ∧ c30rTod5ActualClockDualSquare (M y) stationTime<0
    rw [rd,clock,rc]
    exact ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (Γp y Y₀))) (γp y Y₀),
      div_neg_of_neg_of_pos (by norm_num) (Γp y Y₀)⟩
  obtain ⟨η,ηp,ε,εp,safe⟩ :=
    c30rTod5_one_compact_inner_model_clock_room_pays_the_same_scaled_physical_inverse_margin K KC P PC good
  apply c30rTod5_the_real_normalized_inner_clock_negative_margin_forces_its_own_old_inverse_time_to_diverge
    l g G J r η ηp zero pos field
  filter_upwards [approx ε εp] with x X
  obtain ⟨y,Y₀,H⟩ := X
  exact (safe y Y₀ _ H).2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_degenerate_normalized_clock_model_forces_its_same_original_inverse_time_to_diverge