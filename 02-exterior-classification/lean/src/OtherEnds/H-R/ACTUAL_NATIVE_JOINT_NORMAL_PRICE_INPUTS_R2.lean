import TOD6_OTHER_END_ACTUAL_NATIVE_CUT_INVERSE_ORDINARY_FIRST_PRICE_R3
import TOD6_OTHER_END_ACTUAL_NATIVE_BLOCK_INV_SYMM_AND_METRIC_READ
import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_NO_FINITE_ESCAPE_R2
open Set Filter Function
open scoped Topology Manifold Matrix ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Joint native spatial price: same original h, h⁻¹ and K, on one
far region and with one AF constant. Applies to either ordinary sign
and both corner sheets without imposing a stationary sign on T. -/
theorem OriginalKIDEndContext.other_end_actual_same_original_cut_joint_normal_price_inputs
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ max Q.R 1, ∃ C > 0, ∀ x : SpaceModel, R < ‖x‖ →
      let h := Q.endMetric
      let α := Q.selectedEnd.exponent
      let weight := ‖x‖^(-1-α)
      IsUnit (h x).det ∧
      (∀ u, (1/2:ℝ)*‖u‖^2 ≤ endMatrixPair (h x) u u) ∧
      (∀ u v, endMatrixPair (h x) u v = endMatrixPair (h x) v u) ∧
      (∀ i j, ContDiffAt ℝ ∞ (fun y => h y i j) x ∧
        ContDiffAt ℝ ∞ (fun y => (h y)⁻¹ i j) x ∧
        |h x i j| ≤ 2 ∧ |(h x)⁻¹ i j| ≤ 2 ∧
        |Q.endSecond x i j| ≤ C*weight ∧
        ‖fderiv ℝ (fun y => h y i j) x‖ ≤ C*weight) := by
  obtain ⟨R,hR,Sup⟩ := Q.norm_original_far_selected_chart_supply
  obtain ⟨RB,hRB,_,_,hI⟩ := Q.other_end_actual_native_cut_inverse_ordinary_first_price
  obtain ⟨RF,_,hF⟩ := Q.raw.other_end_arbitrary_metricFloor Q.selectedEnd
  obtain ⟨RM,_,hM⟩ := Q.other_end_actual_native_block_symm_inv_and_metric_read
  obtain ⟨C,hC,hAF⟩ := original_AFFalloff_one_coefficient Q.selectedEnd.af
  let R₀ := max (max R RB) (max RF RM)
  refine ⟨R₀,(hR.trans (le_max_left _ _)).trans (le_max_left _ _),C,hC,?_⟩
  intro x hx h α weight
  have hxR : R < ‖x‖ := ((le_max_left R RB).trans (le_max_left (max R RB) (max RF RM))).trans_lt hx
  have hxI : RB < ‖x‖ := ((le_max_right R RB).trans (le_max_left (max R RB) (max RF RM))).trans_lt hx
  have hxF : RF < ‖x‖ := ((le_max_left RF RM).trans (le_max_right (max R RB) (max RF RM))).trans_lt hx
  have hxM : RM < ‖x‖ := ((le_max_right RF RM).trans (le_max_right (max R RB) (max RF RM))).trans_lt hx
  let O := anyEnd_normEndTailGerm Q (Q.selectedEnd.ι x) R
  obtain ⟨hO,hxO,hRad,hChart,hDet,hClose⟩ := Sup x hxR
  obtain ⟨_,_,_,hPhys⟩ := hM x hxM
  have hRead (u v : SpaceModel) :
      endMatrixPair (h x) u v = Q.raw.g (Q.selectedEnd.ι x)
        (mfderiv CutModel STModel Q.selectedEnd.ι x u) (mfderiv CutModel STModel Q.selectedEnd.ι x v) :=
    (hPhys u v).trans (Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric Q.selectedEnd x u v)
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans (((le_max_right Q.R 1).trans hR).trans_lt hxR)
  have hFar := Q.beyond_original_radius.trans (hRad x hxO)
  have hCof := hAF x hFar hx0
  refine ⟨hDet x hxO,fun u => by rw [hRead]; exact hF x hxF u,
    fun u v => by rw [hRead,hRead]; exact actualMetric_symmetry Q.raw.g Q.raw.lorentz _ _ _,
    fun i j => ?_⟩
  have hd := Q.norm_actual_original_endMetric_contDiffAt_top
    (Q.selectedEnd.ι x) (hRad x hxO) (hChart x hxO) i j
  have hSize : |h x i j| ≤ 2 := by
    have h1 : |(if i=j then (1:ℝ) else 0)| ≤ 1 := by split <;> norm_num
    have h2 := hClose i j
    calc
      |h x i j| = |(h x i j-(if i=j then 1 else 0))+(if i=j then 1 else 0)| := by rw [sub_add_cancel]
      _ ≤ 1/6+1 := (abs_add_le _ _).trans (add_le_add h2 h1)
      _ ≤ _ := by norm_num
  have hd' := hd.differentiableAt (by simp)
  have hK := hCof.2 i j 0 (by decide)
  rw [norm_iteratedFDeriv_zero] at hK
  have hD := hCof.1 i j 1 (by decide)
  rw [norm_iteratedFDeriv_one,(hd'.hasFDerivAt.sub_const _).fderiv] at hD
  exact ⟨hd,(hI x hxI i j).1,hSize,(hI x hxI i j).2.1,
    by simpa only [weight,α,Real.norm_eq_abs,Nat.cast_zero,sub_zero,
      show -(1+Q.selectedEnd.exponent) = -1-Q.selectedEnd.exponent by ring] using hK,
    by simpa only [weight,α,Nat.cast_one,show -Q.selectedEnd.exponent-1 = -1-Q.selectedEnd.exponent by ring] using hD⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_same_original_cut_joint_normal_price_inputs
