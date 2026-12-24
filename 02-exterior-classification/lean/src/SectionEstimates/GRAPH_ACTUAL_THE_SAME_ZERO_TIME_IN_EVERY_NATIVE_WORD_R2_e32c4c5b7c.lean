import TOD4_TOD5_GRAPH_ACTUAL_EVERY_ORIGINAL_GAUSSIAN_WORD_COMMUTES_WITH_THE_TRUE_ZERO_TIME_RADIAL_SCALING_R2
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix WedgeEdge
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNH_the_same_reference_axis_weights_are_bounded_and_move_by_at_most_the_scale
    (ε : ℝ) (ε₀ : 0≤ε) (ε₁ : ε≤1) (I : List Ix4) :
    (I.map (actualNHReferenceRadialScaleWeight ε)).prod∈Icc (0:ℝ) 1 ∧
      (I.map (actualNHReferenceRadialScaleWeight 0)).prod∈Icc (0:ℝ) 1 ∧
      |(I.map (actualNHReferenceRadialScaleWeight ε)).prod-
        (I.map (actualNHReferenceRadialScaleWeight 0)).prod|≤(I.length:ℝ)*ε := by
  have P (i : Ix4) : actualNHReferenceRadialScaleWeight ε i∈Icc (0:ℝ) 1 :=
    by fin_cases i <;> simp [actualNHReferenceRadialScaleWeight,ε₀,ε₁]
  have Q (i : Ix4) : actualNHReferenceRadialScaleWeight 0 i∈Icc (0:ℝ) 1 :=
    by fin_cases i <;> simp [actualNHReferenceRadialScaleWeight]
  have D (i : Ix4) : |actualNHReferenceRadialScaleWeight ε i-actualNHReferenceRadialScaleWeight 0 i|≤ε :=
    by fin_cases i <;> simp [actualNHReferenceRadialScaleWeight,abs_of_nonneg ε₀,ε₀]
  induction I with
  | nil => simp
  | cons i I ih =>
    let a := actualNHReferenceRadialScaleWeight ε i
    let b := actualNHReferenceRadialScaleWeight 0 i
    let u := (I.map (actualNHReferenceRadialScaleWeight ε)).prod
    let v := (I.map (actualNHReferenceRadialScaleWeight 0)).prod
    have an : 0≤a := (P i).1
    have au : a≤1 := (P i).2
    have bn : 0≤b := (Q i).1
    have bu : b≤1 := (Q i).2
    change a*u∈Icc (0:ℝ) 1 ∧ b*v∈Icc (0:ℝ) 1∧|a*u-b*v|≤((I.length+1:ℕ):ℝ)*ε
    refine ⟨⟨mul_nonneg an ih.1.1,?_⟩,⟨mul_nonneg bn ih.2.1.1,?_⟩,?_⟩
    · simpa only [one_mul] using mul_le_mul au ih.1.2 ih.1.1 zero_le_one
    · simpa only [one_mul] using mul_le_mul bu ih.2.1.2 ih.2.1.1 zero_le_one
    have E : a*u-b*v=a*(u-v)+(a-b)*v := by ring
    rw [E]
    calc
      _ ≤ |a*(u-v)|+|(a-b)*v| := abs_add_le _ _
      _ ≤ 1*((I.length:ℝ)*ε)+ε*1 := by
        rw [abs_mul,abs_mul,abs_of_nonneg an,abs_of_nonneg ih.2.1.1]
        exact add_le_add (mul_le_mul au ih.2.2 (abs_nonneg _) zero_le_one)
          (mul_le_mul (D i) ih.2.1.2 ih.2.1.1 ε₀)
      _ = _ := by push_cast; ring

set_option maxHeartbeats 7100000 in
/-- On the same compact zero-time physical coefficient box,
every exact written Gaussian derivative word changes by
O(ε) when the true radial scale moves away from the sheet.
Unchanged angular labels and the exact radial line are used
before taking the derivatives, including mixed words. -/
theorem actualNH_every_same_true_reference_word_has_linear_radial_scale_error
    (f : SpaceTimeModel→ℝ) (U K V : Set SpaceTimeModel)
    (Uo : IsOpen U) (Vo : IsOpen V) (KC : IsCompact K) (Kv : Convex ℝ K) (KU : K⊆U)
    (F : ContDiffOn ℝ ∞ f U)
    (admit : ∀ ε∈Icc (0:ℝ) 1, MapsTo (actualNHReferenceRadialScaleCL ε) V K)
    (r : ℝ) (r₀ : 0≤r) (rad : ∀ x∈V,|axisRead 1 x|≤r) (I : List Ix4) :
    ∃ A≥0,∀ ε∈Icc (0:ℝ) 1,∀ x∈V,
      |gncActualOrdinaryWord I (f∘actualNHReferenceRadialScaleCL ε) x-
        gncActualOrdinaryWord I (f∘actualNHReferenceRadialScaleCL 0) x|≤A*ε := by
  let u := gncActualOrdinaryWord I f
  have uC : ContDiffOn ℝ ∞ u U := by
    change ContDiffOn ℝ ∞ (gncActualOrdinaryWord I f) U
    induction I with
    | nil => exact F
    | cons i J IH => exact gnc_actual_smooth_partial_on_open _ _ Uo IH i
  have uD : ContinuousOn (fun q=>‖fderiv ℝ u q‖) K :=
    ((uC.continuousOn_fderiv_of_isOpen Uo (by simp)).norm).mono KU
  obtain ⟨M,HM⟩ := KC.bddAbove_image (uC.continuousOn.norm.mono KU)
  obtain ⟨N,HN⟩ := KC.bddAbove_image uD
  let M₁ := max M 0
  let N₁ := max N 0
  let D := N₁*r*‖eAxis 1‖
  let A := D+(I.length:ℝ)*M₁
  have P : 0≤A := add_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) r₀) (norm_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
  refine ⟨A,P,?_⟩
  intro ε E x X
  let y := actualNHReferenceRadialScaleCL ε x
  let z := actualNHReferenceRadialScaleCL 0 x
  let a := (I.map (actualNHReferenceRadialScaleWeight ε)).prod
  let b := (I.map (actualNHReferenceRadialScaleWeight 0)).prod
  have Y : y∈K := admit ε E X
  have Z : z∈K := admit 0 ⟨le_rfl,zero_le_one⟩ X
  have B : |u z|≤M₁ := by
    rw [←Real.norm_eq_abs]
    exact (HM ⟨z,Z,rfl⟩).trans (le_max_left M (0:ℝ))
  have E₁ :=
    actualNH_genuine_axis_linear_scaling_controls_all_same_ordinary_gaussian_words
      (actualNHReferenceRadialScaleCL ε) (actualNHReferenceRadialScaleWeight ε)
      (actualNH_physical_zero_time_reference_axes ε) f U V Uo Vo (fun _ X=>KU (admit ε E X)) F I X
  have E₀ :=
    actualNH_genuine_axis_linear_scaling_controls_all_same_ordinary_gaussian_words
      (actualNHReferenceRadialScaleCL 0) (actualNHReferenceRadialScaleWeight 0)
      (actualNH_physical_zero_time_reference_axes 0) f U V Uo Vo
      (fun _ X=>KU (admit 0 ⟨le_rfl,zero_le_one⟩ X)) F I X
  rw [E₁,E₀]
  have d : ‖y-z‖≤ε*r*‖eAxis 1‖ := by
    change ‖actualNHReferenceRadialScaleCL ε x-actualNHReferenceRadialScaleCL 0 x‖≤_
    rw [actualNH_physical_zero_time_reference_scale_moves_along_the_same_radial_line ε x,add_sub_cancel_left,
      norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg E.1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rad x X) E.1) (norm_nonneg _)
  have UZ' : ‖u y-u z‖≤N₁*‖y-z‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun q Q=>((uC.contDiffAt (Uo.mem_nhds (KU Q))).differentiableAt (by simp)))
      (fun q Q=>(HN ⟨q,Q,rfl⟩).trans (le_max_left N (0:ℝ))) Kv Z Y
  have UZ : |u y-u z|≤D*ε := by
    rw [←Real.norm_eq_abs]
    exact UZ'.trans ((mul_le_mul_of_nonneg_left d (le_max_right N (0:ℝ))).trans_eq (by dsimp [D]; ring))
  obtain ⟨aB,bB,jump⟩ := actualNH_the_same_reference_axis_weights_are_bounded_and_move_by_at_most_the_scale ε E.1 E.2 I
  change |a*u y-b*u z|≤A*ε
  rw [show a*u y-b*u z=a*(u y-u z)+(a-b)*u z by ring]
  calc
    _ ≤ |a*(u y-u z)|+|(a-b)*u z| := abs_add_le _ _
    _ ≤ 1*(D*ε)+((I.length:ℝ)*ε)*M₁ := by
      rw [abs_mul,abs_mul,abs_of_nonneg aB.1]
      exact add_le_add (mul_le_mul aB.2 UZ (abs_nonneg _) zero_le_one)
        (mul_le_mul jump B (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) E.1))
    _ = A*ε := by dsimp only [A]; ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualNH_the_same_reference_axis_weights_are_bounded_and_move_by_at_most_the_scale
#print axioms EMClassification.Tod4.actualNH_every_same_true_reference_word_has_linear_radial_scale_error
