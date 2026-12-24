import C30RTod5TheTrueUniformFourSlotErrorPreservesTheOriginalDensityClockSpatialBlockAndFullBilinearBoundR2
import C30RTod5TheOriginalInnerClockInversePriceSurvivesItsTrueScaledPhysicalCoframeR3

namespace EMClassification.Tod4
open Set Function Filter Matrix WedgeEdge
open Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology Matrix.Norms.Elementwise BigOperators
noncomputable section
set_option autoImplicit false

/-- The sixteen true uniformly controlled entries buy one common
thickness. Material time is a free, unbounded parameter here. -/
theorem c30rTod5_the_same_full_matrix_of_the_original_ring_is_uniformly_close_at_every_real_material_time
    {Y:Type*}(K:Set Y)(G₀:Y→Matrix Ix4 Ix4 ℝ)(G:ℝ→ℝ→Y→Matrix Ix4 Ix4 ℝ)
    (rate:∀i j:Ix4,∃B≥0,∀ε∈Ioo (0:ℝ) 1,∀s:ℝ,∀y∈K,|G ε s y i j-G₀ y i j|≤B*ε)
    (η:ℝ)(ηp:0<η) :
    ∃ ε₀>0,ε₀≤1 ∧ ∀ε∈Ioo (0:ℝ) ε₀,∀s:ℝ,∀y∈K,
      ‖G ε s y-G₀ y‖<η ∧ ∀i j:Ix4,|G ε s y i j-G₀ y i j|≤η := by
  classical
  choose B B0 Br using rate
  let C:=1+∑i:Ix4,∑j:Ix4,B i j
  have cp:0<C:=add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>B0 i j)))
  have e(i j:Ix4):B i j≤C:=by
    have one:B i j≤∑k:Ix4,B i k:=Finset.single_le_sum (fun k _=>B0 i k) (Finset.mem_univ j)
    have two:(∑k:Ix4,B i k)≤∑l:Ix4,∑k:Ix4,B l k:=
      Finset.single_le_sum (fun l _=>Finset.sum_nonneg (fun k _=>B0 l k)) (Finset.mem_univ i)
    exact (one.trans two).trans (le_add_of_nonneg_left zero_le_one)
  let ε₀:=min 1 (η/C)
  have εp:0<ε₀:=lt_min zero_lt_one (div_pos ηp cp)
  refine ⟨ε₀,εp,min_le_left _ _,?_⟩
  intro ε εr s y yk
  have E:ε∈Ioo (0:ℝ) 1:=⟨εr.1,εr.2.trans_le (min_le_left _ _)⟩
  have Ce:C*ε<η:=by
    rw [mul_comm]
    exact (lt_div_iff₀ cp).mp (εr.2.trans_le (min_le_right _ _))
  have each(i j:Ix4):|G ε s y i j-G₀ y i j|≤C*ε:=
    (Br i j ε E s y yk).trans (mul_le_mul_of_nonneg_right (e i j) εr.1.le)
  have mn:‖G ε s y-G₀ y‖≤C*ε:=by
    rw [Matrix.norm_le_iff (mul_nonneg cp.le εr.1.le)]
    intro i j
    exact (Real.norm_eq_abs _).trans_le (each i j)
  exact ⟨mn.trans_lt Ce,fun i j=>(each i j).trans Ce.le⟩

/-- One true compact angular model in its own density frame pays a
single perturbation window preserving the old metric's clock inverse
square and its full positive time-zero spatial block. Neither the
slope nor the spacetime observation time has to be chosen common. -/
theorem c30rTod5_the_same_compact_true_density_model_pays_one_uniform_all_time_temporal_and_spatial_perturbation_window
    {Y E:Type*}[TopologicalSpace Y][NormedAddCommGroup E][NormedSpace ℝ E]
    (K:Set Y)(KC:IsCompact K)
    (G₀:Y→Matrix Ix4 Ix4 ℝ)(τ₀:Y→Ix4→ℝ)(G:ℝ→ℝ→Y→Matrix Ix4 Ix4 ℝ)
    (P:ContinuousOn (fun y=>((G₀ y,τ₀ y):C30RTod5ActualClockPair)) K)
    (valid:∀y∈K,(G₀ y).det<0∧c30rTod5ActualClockDualSquare (G₀ y) (τ₀ y)<0)
    (rate:∀i j:Ix4,∃B≥0,∀ε∈Ioo (0:ℝ) 1,∀s:ℝ,∀y∈K,|G ε s y i j-G₀ y i j|≤B*ε)
    (J:Y→(ℝ×E)→L[ℝ]SpaceTimeModel)(M c K₀:ℝ)(M0:0≤M)(cp:0<c)
    (legs:∀y∈K,∀u:ℝ×E,∀i:Ix4,|(J y u).ofLp i|≤M*‖u‖)
    (space:∀y∈K,let B:=(chartB (fun _=>G₀ y) 0).bilinearComp (J y) (J y)
      ‖B‖≤K₀ ∧ ∀w:E,(2*c)*‖w‖^2≤B (0,w) (0,w)) :
    ∃ η>0,∃ ε₀>0,ε₀≤1 ∧ ∀ε∈Ioo (0:ℝ) ε₀,∀s:ℝ,∀y∈K,
     (G ε s y).det<0 ∧ c30rTod5ActualClockDualSquare (G ε s y) (τ₀ y)≤ -η ∧
     let B:=(chartB (fun _=>G ε s y) 0).bilinearComp (J y) (J y)
     ‖B‖≤K₀+c ∧ ∀w:E,c*‖w‖^2≤B (0,w) (0,w) := by
  obtain ⟨η,ηp,ρ,ρp,temporal⟩:=c30rTod5_one_compact_inner_model_clock_room_pays_the_same_scaled_physical_inverse_margin
    K KC (fun y=>(G₀ y,τ₀ y)) P valid
  let a:=min ρ (c/(1+16*M^2))
  have ap:0<a:=lt_min ρp (div_pos cp (by positivity))
  obtain ⟨ε₀,εp,ε1,approx⟩:=c30rTod5_the_same_full_matrix_of_the_original_ring_is_uniformly_close_at_every_real_material_time
    K G₀ G rate a ap
  refine ⟨η,ηp,ε₀,εp,ε1,?_⟩
  intro ε er s y yk
  obtain ⟨near,slots⟩:=approx ε er s y yk
  have dist:dist (G ε s y,τ₀ y) (G₀ y,τ₀ y)<ρ:=by
    rw [dist_eq_norm,Prod.norm_def]
    change max ‖G ε s y-G₀ y‖ ‖τ₀ y-τ₀ y‖<ρ
    rw [sub_self,norm_zero,max_eq_left (norm_nonneg _)]
    exact near.trans_le (min_le_left _ _)
  obtain ⟨det,inv⟩:=temporal y yk (G ε s y,τ₀ y) dist
  refine ⟨det,inv,?_⟩
  have err:=c30rTod5_the_actual_four_written_metric_error_bounds_the_operator_difference_in_the_same_native_frame
    (fun _=>G ε s y) (fun _=>G₀ y) 0 (J y) a M ap.le M0 slots (legs y yk)
  have uniform:16*a*M^2≤c:=by
    have h:a*(1+16*M^2)≤c:=
      (le_div_iff₀ (show 0<1+16*M^2 by positivity)).mp (min_le_right _ _)
    linarith only [h,ap.le]
  exact c30rTod5_a_true_clock_spatial_block_keeps_its_coercivity_and_full_operator_bound_under_its_actual_small_error
    _ _ c K₀ cp (space y yk).2 (space y yk).1 (err.trans uniform)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_full_matrix_of_the_original_ring_is_uniformly_close_at_every_real_material_time
#print axioms EMClassification.Tod4.c30rTod5_the_same_compact_true_density_model_pays_one_uniform_all_time_temporal_and_spatial_perturbation_window
