import TOD4_S1_ACTUAL_FINITE_ARC_SAME_TRUE_UNIT_AUXILIARY_ARCLENGTH

open Set Filter Function Metric MeasureTheory
open scoped Topology Interval
namespace EMClassification.Tod4
noncomputable section

/-- The linear reparametrization of each actual tangent does not
change its widened physical causal orientation. -/
theorem actualS1_widened_physical_tangent_keeps_cone_under_positive_rescale
    (A : ChartBilinear) (V u : SpaceTimeModel) (e c : ℝ) (c0 : 0<c) :
    let B := actualS1WidenedObserverConeForm A V e
    (B (c • u) (c • u)<0 ∧ B (c • u) V<0) ↔ (B u u<0 ∧ B u V<0) := by
  intro B
  have Q : B (c • u) (c • u)=c^2*B u u := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    ring
  have F : B (c • u) V=c*B u V := by rw [map_smul,_root_.smul_apply,smul_eq_mul]
  rw [Q,F]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨neg_of_mul_neg_right h (sq_nonneg _),neg_of_mul_neg_right g c0.le⟩
  · rintro ⟨h,g⟩
    exact ⟨mul_neg_of_pos_of_neg (sq_pos_of_pos c0) h,mul_neg_of_pos_of_neg c0 g⟩

/-- An actual widened timelike piece retains its entire physical
oriented cone, old end events and material length after using
its same auxiliary unit pace. -/
theorem actualS1_same_native_widened_timelike_piece_has_original_unit_speed
    (G : SpaceTimeModel→ChartBilinear) (V x v : ℝ→SpaceTimeModel)
    (W : SpaceTimeModel→SpaceTimeModel) (a b e : ℝ) (ab : a≤b)
    (readV : ∀ s∈Icc a b,V s=W (x s))
    (D : ∀ s∈Icc a b,HasDerivAt x (v s) s)
    (ρC : ContinuousOn (fun s=>Real.sqrt
      (horizon_auxiliary_observer_form (G (x s)) (W (x s)) (v s) (v s))) (Icc a b))
    (R : ∀ s∈Icc a b,0<horizon_auxiliary_observer_form (G (x s)) (W (x s)) (v s) (v s))
    (timelike : ∀ s∈Icc a b,
      let B := actualS1WidenedObserverConeForm (G (x s)) (V s) e
      B (v s) (v s)<0 ∧ B (v s) (V s)<0) :
    let A := fun y=>horizon_auxiliary_observer_form (G y) (W y)
    let L := ∫ s in a..b,Real.sqrt (A (x s) (v s) (v s))
    ∃ (p u : ℝ→SpaceTimeModel),p 0=x a ∧ p L=x b ∧ ContinuousOn p (Icc 0 L) ∧
      MapsTo p (Icc 0 L) (x '' Icc a b) ∧ ∀ s∈Icc 0 L,
        HasDerivAt p (u s) s ∧ A (p s) (u s) (u s)=1 ∧
          let B := actualS1WidenedObserverConeForm (G (p s)) (W (p s)) e
          B (u s) (u s)<0 ∧ B (u s) (W (p s))<0 := by
  intro A L
  let ρ := fun s=>Real.sqrt (A (x s) (v s) (v s))
  obtain ⟨τ,_C,_M,_L0,T0,TL,W₀,J⟩ :=
    actualS1_original_regular_finite_arc_uses_own_positive_auxiliary_clock A x v a b ab D ρC R
  let p := x∘τ
  let u := fun s=>(ρ (τ s))⁻¹ • v (τ s)
  refine ⟨p,u,congrArg x T0,congrArg x TL,?_,fun s S=>⟨τ s,W₀ S,rfl⟩,?_⟩
  · intro s S
    exact (J s S).2.1.continuousAt.continuousWithinAt
  · intro s S
    have T := W₀ S
    refine ⟨(J s S).2.1,(J s S).2.2,?_⟩
    have U := (actualS1_widened_physical_tangent_keeps_cone_under_positive_rescale
      (G (p s)) (W (p s)) (v (τ s)) e (ρ (τ s))⁻¹ (J s S).1).mpr
    apply U
    simpa only [p,Function.comp_apply,readV (τ s) T] using timelike (τ s) T

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_widened_physical_tangent_keeps_cone_under_positive_rescale
#print axioms EMClassification.Tod4.actualS1_same_native_widened_timelike_piece_has_original_unit_speed
