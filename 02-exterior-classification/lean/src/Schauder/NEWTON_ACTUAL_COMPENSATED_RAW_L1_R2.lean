import TOD4_SCHAUDER_NEWTON_ACTUAL_COMPENSATED_SPLIT_R6

/-! Absolute integrability of the actual compensated Newton slot
for every bounded compactly supported Hölder datum. This is also
the linearity witness for adding the exact two offset sources. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

theorem actualNewton_compensated_raw_integrable
    (u : SpaceModel→ℝ) (hu : Measurable u) (x : SpaceModel) (α S B C : ℝ)
    (hα : 0<α) (hS : tsupport u⊆closedBall (0:SpaceModel) S)
    (_hB : 0≤B) (hU : ∀ y,|u y|≤B)
    (hC : 0≤C) (hH : ∀ y,|u (x-y)-u x|≤C*‖y‖^α) (i j : Ix3) :
    Integrable (fun y=>graphNewtonHessian y i j*graphNewtonSubtractedSource u x y)
      (volume : Measure SpaceModel) := by
  let R := 2+‖x‖+max S 0
  let Q := closedBall (0:SpaceModel) 1
  let K := fun y=>graphNewtonHessian y i j
  let D := graphNewtonCenteredOpenClosedAnnulus 0 1 R
  let F := fun y=>K y*(u (x-y)-u x)
  let G := fun y=>K y*u (x-y)
  have hR : 1≤R := by dsimp only [R]; linarith only [norm_nonneg x,le_max_right S 0]
  have hQR : ‖x‖+S≤R := by dsimp only [R]; linarith only [le_max_left S 0]
  have mQ : MeasurableSet Q := measurableSet_closedBall
  have mD : MeasurableSet D := graphNewtonCenteredOpenClosedAnnulus_measurable _ _ _
  have iF : IntegrableOn F Q :=
    (actualNewton_Hessian_near_closed_price u hu x α 1 C hα one_pos hC hH i j).1
  have hD : ∀ y,y∈D ↔ 1<‖y‖ ∧ ‖y‖≤R := by
    intro y
    change 1<‖y-(0:SpaceModel)‖ ∧ ‖y-(0:SpaceModel)‖≤R ↔ _
    simp only [sub_zero]
  have hDSub : D⊆graphNewtonAnnulus 1 R := by
    intro y hy
    exact ⟨((hD y).mp hy).1.le,((hD y).mp hy).2⟩
  have iK : IntegrableOn K D := (actualNewtonHessian_integrable_annulus 1 R one_pos i j).mono_set hDSub
  have iG : IntegrableOn G D := (iK.abs.const_mul B).mono'
    (((actualNewton_Hessian_slot_measurable i j).mul (hu.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
    (Eventually.of_forall (fun y=>by
      change ‖K y*u (x-y)‖≤B*|K y|
      rw [Real.norm_eq_abs,abs_mul,mul_comm (|K y|)]
      exact mul_le_mul_of_nonneg_right (hU _) (abs_nonneg _)))
  have E : (fun y=>K y*graphNewtonSubtractedSource u x y)=fun y=>Q.indicator F y+D.indicator G y := by
    funext y
    have A : y∈graphNewtonAnnulus 0 1 ↔ ‖y‖≤1 := ⟨And.right,fun a=>⟨norm_nonneg _,a⟩⟩
    have B : y∈Q ↔ ‖y‖≤1 := by simp only [Q,mem_closedBall,dist_zero_right]
    by_cases hy : ‖y‖≤1
    · rw [indicator_of_mem (B.mpr hy),indicator_of_notMem (fun d=>(not_lt_of_ge hy) ((hD y).mp d).1),
        add_zero,graphNewtonSubtractedSource,indicator_of_mem (A.mpr hy)]
    · rw [indicator_of_notMem (fun q=>hy (B.mp q)),zero_add,graphNewtonSubtractedSource,
        indicator_of_notMem (fun q=>hy (A.mp q)),sub_zero]
      by_cases q : ‖y‖≤R
      · rw [indicator_of_mem ((hD y).mpr ⟨lt_of_not_ge hy,q⟩)]
      · have hZero : u (x-y)=0 := by
          by_contra! hp
          have hs : ‖x-y‖≤S := by
            simpa only [mem_closedBall,dist_zero_right] using
              hS (subset_tsupport u (show x-y∈Function.support u from hp))
          have hY := norm_sub_le x (x-y)
          rw [show x-(x-y)=y by abel] at hY
          exact q ((hY.trans (add_le_add le_rfl hs)).trans hQR)
        rw [indicator_of_notMem (fun d=>q ((hD y).mp d).2),hZero,mul_zero]
  change Integrable (fun y=>K y*graphNewtonSubtractedSource u x y) _
  rw [E]
  exact ((integrable_indicator_iff mQ).2 iF).add ((integrable_indicator_iff mD).2 iG)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_compensated_raw_integrable
