import TOD4_SCHAUDER_NEWTON_ACTUAL_HESSIAN_SINGULAR_REPRESENTATION_R2
import TOD4_SCHAUDER_NEWTON_ACTUAL_HALFOPEN_CANCELLATION
import TOD4_SCHAUDER_NEWTON_ACTUAL_FAR_COMMON_REGION_R5

/-! Split the true compensated Newton integral at arbitrary inner
radius and any outer radius enclosing the translated support. Moving
its inner compensation from radius one loses precisely zero by the
original angular cancellation. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNewton_Hessian_near_closed_price
    (u : SpaceModel→ℝ) (hu : Measurable u) (x : SpaceModel) (α a C : ℝ)
    (hα : 0<α) (ha : 0<a) (hC : 0≤C)
    (hH : ∀ y,|u (x-y)-u x|≤C*‖y‖^α) (i j : Ix3) :
    let F := fun y=>graphNewtonHessian y i j*(u (x-y)-u x)
    IntegrableOn F (closedBall 0 a) (volume : Measure SpaceModel) ∧
      (∫ y in closedBall (0:SpaceModel) a,|F y|)≤4*C*((2*a)^α/α) := by
  intro F
  have h := actualNewton_nearHolder_integrable_and_price u hu x α (2*a) C hα
    (by positivity) hC hH i j
  have hSub : closedBall (0:SpaceModel) a ⊆ ball 0 (2*a) :=
    closedBall_subset_ball (by linarith only [ha])
  refine ⟨h.1.mono_set hSub,?_⟩
  have L := setIntegral_mono_set h.1.abs
    (Eventually.of_forall (fun y=>abs_nonneg (F y))) (Eventually.of_forall (fun y hy=>hSub hy))
  exact L.trans h.2

theorem actualNewton_Hessian_integrable_outer_annulus
    (u : SpaceModel→ℝ) (hu : Measurable u) (x : SpaceModel) (B a R : ℝ)
    (ha : 0<a) (_hB : 0≤B) (hU : ∀ y,|u y|≤B) (i j : Ix3) :
    IntegrableOn (fun y=>graphNewtonHessian y i j*(u (x-y)-u x))
      (graphNewtonCenteredOpenClosedAnnulus 0 a R) (volume : Measure SpaceModel) := by
  let S := graphNewtonCenteredOpenClosedAnnulus 0 a R
  let K := fun y=>graphNewtonHessian y i j
  let W := fun y=>K y*(u (x-y)-u x)
  have hSub : S⊆graphNewtonAnnulus a R := by
    intro y hy
    change a<‖y-(0:SpaceModel)‖ ∧ ‖y-(0:SpaceModel)‖≤R at hy
    change a≤‖y‖ ∧ ‖y‖≤R
    rw [sub_zero] at hy
    exact ⟨hy.1.le,hy.2⟩
  have hI : IntegrableOn K S := (actualNewtonHessian_integrable_annulus a R ha i j).mono_set hSub
  have mW : Measurable W := (actualNewton_Hessian_slot_measurable i j).mul
    ((hu.comp (measurable_const.sub measurable_id)).sub measurable_const)
  apply (hI.abs.const_mul (2*B)).mono' mW.aestronglyMeasurable
  filter_upwards with y
  change ‖W y‖≤2*B*|K y|
  rw [Real.norm_eq_abs,show W y=K y*(u (x-y)-u x) from rfl,abs_mul,mul_comm (|K y|)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h := (abs_sub (u (x-y)) (u x)).trans (add_le_add (hU _) (hU _))
  linarith only [h]

theorem actualNewton_compensated_integral_split_at_real_radii
    (u : SpaceModel→ℝ) (hu : Measurable u) (x : SpaceModel) (α a R S B C : ℝ)
    (hα : 0<α) (ha : 0<a) (haR : a≤R) (h₁R : 1≤R)
    (hSR : ‖x‖+S≤R) (hSupp : tsupport u⊆closedBall (0:SpaceModel) S)
    (hB : 0≤B) (hU : ∀ y,|u y|≤B) (hC : 0≤C)
    (hH : ∀ y,|u (x-y)-u x|≤C*‖y‖^α) (i j : Ix3) :
    let F := fun y=>graphNewtonHessian y i j*(u (x-y)-u x)
    (∫ y,graphNewtonHessian y i j*graphNewtonSubtractedSource u x y)=
      (∫ y in closedBall (0:SpaceModel) a,F y)+
        (∫ y in graphNewtonCenteredOpenClosedAnnulus 0 a R,F y) := by
  intro F
  let K := fun y=>graphNewtonHessian y i j
  let Q := closedBall (0:SpaceModel) R
  let P := closedBall (0:SpaceModel) a
  let D := graphNewtonCenteredOpenClosedAnnulus 0 a R
  let W := graphNewtonCenteredOpenClosedAnnulus 0 1 R
  have mQ : MeasurableSet Q := measurableSet_closedBall
  have mD : MeasurableSet D := graphNewtonCenteredOpenClosedAnnulus_measurable _ _ _
  have mW : MeasurableSet W := graphNewtonCenteredOpenClosedAnnulus_measurable _ _ _
  have aI : IntegrableOn F P := (actualNewton_Hessian_near_closed_price u hu x α a C hα ha hC hH i j).1
  have dI : IntegrableOn F D := actualNewton_Hessian_integrable_outer_annulus u hu x B a R ha hB hU i j
  have wSub : W⊆graphNewtonAnnulus 1 R := by
    intro y hy
    change 1<‖y-(0:SpaceModel)‖ ∧ ‖y-(0:SpaceModel)‖≤R at hy
    change 1≤‖y‖ ∧ ‖y‖≤R
    rw [sub_zero] at hy
    exact ⟨hy.1.le,hy.2⟩
  have wI : IntegrableOn (fun y=>K y*u x) W :=
    ((actualNewtonHessian_integrable_annulus 1 R one_pos i j).mono_set wSub).mul_const _
  have hQ : P∪D=Q := by
    ext y
    change ((y∈closedBall (0:SpaceModel) a) ∨ (a<‖y-(0:SpaceModel)‖ ∧ ‖y-(0:SpaceModel)‖≤R)) ↔
      y∈closedBall (0:SpaceModel) R
    simp only [mem_closedBall,dist_zero_right,sub_zero]
    exact ⟨fun h=>h.elim (fun q=>q.trans haR) And.right,fun h=>
      (le_or_gt ‖y‖ a).elim Or.inl (fun q=>Or.inr ⟨q,h⟩)⟩
  have sep : Disjoint P D := Set.disjoint_left.mpr (fun y hp hd=>by
    have b : ‖y‖≤a := by
      change y∈closedBall (0:SpaceModel) a at hp
      simpa only [mem_closedBall,dist_zero_right] using hp
    have d : a<‖y‖ := by simpa only [sub_zero] using hd.1
    exact (not_lt_of_ge b) d)
  have qI : IntegrableOn F Q := hQ ▸ aI.union dI
  have E : (fun y=>K y*graphNewtonSubtractedSource u x y)=
      fun y=>Q.indicator F y+W.indicator (fun y=>K y*u x) y := by
    ext y
    have A : y∈graphNewtonAnnulus 0 1 ↔ ‖y‖≤1 := ⟨And.right,fun h=>⟨norm_nonneg _,h⟩⟩
    have B : y∈Q ↔ ‖y‖≤R := by simp only [Q,mem_closedBall,dist_zero_right]
    have D₁ : y∈W ↔ 1<‖y‖ ∧ ‖y‖≤R := by
      change (1<‖y-(0:SpaceModel)‖ ∧ ‖y-(0:SpaceModel)‖≤R)↔_
      simp only [sub_zero]
    by_cases hy : ‖y‖≤R
    · rw [indicator_of_mem (B.mpr hy)]
      by_cases h : ‖y‖≤1
      · rw [indicator_of_notMem (fun w=>(not_lt_of_ge h) (D₁.mp w).1),add_zero,
          graphNewtonSubtractedSource,indicator_of_mem (A.mpr h)]
      · rw [indicator_of_mem (D₁.mpr ⟨lt_of_not_ge h,hy⟩),graphNewtonSubtractedSource,
          indicator_of_notMem (fun z=>h (A.mp z))]
        dsimp only [F,K]
        ring
    · have h1 : ¬ ‖y‖≤1 := fun h=>hy (h.trans h₁R)
      have hZero : u (x-y)=0 := by
        by_contra! h
        have hS := hSupp (subset_tsupport u (show x-y∈Function.support u from h))
        have hs : ‖x-y‖≤S := by simpa only [mem_closedBall,dist_zero_right] using hS
        have hY := norm_sub_le x (x-y)
        rw [show x-(x-y)=y by abel] at hY
        exact hy ((hY.trans (add_le_add le_rfl hs)).trans hSR)
      rw [indicator_of_notMem (fun q=>hy (B.mp q)),indicator_of_notMem (fun w=>hy (D₁.mp w).2),
        graphNewtonSubtractedSource,indicator_of_notMem (fun z=>h1 (A.mp z)),hZero]
      simp
  change (∫ y,K y*graphNewtonSubtractedSource u x y)=_
  rw [E,integral_add ((integrable_indicator_iff mQ).2 qI) ((integrable_indicator_iff mW).2 wI),
    integral_indicator mQ,integral_indicator mW,integral_mul_const,
    actualNewton_Hessian_halfopen_annulus_cancellation 1 R one_pos h₁R i j,zero_mul,add_zero,
    ←hQ,setIntegral_union sep mD aI dI]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_Hessian_near_closed_price
#print axioms EMClassification.Tod4.actualNewton_Hessian_integrable_outer_annulus
#print axioms EMClassification.Tod4.actualNewton_compensated_integral_split_at_real_radii