import integration_tod3.PairedFluxActualLocalTestedSwitchIntegrable

/-! A bounded inward first-jet book gives an integrable compact-collar
majorant without differentiating the maximum at crossed or tangent ties.
The bounds are in one actual written physical frame; a finite compact
collar cover is enough to use one largest bound. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem actual_spin_written_three_axis_dot_is_bounded_by_three_times_the_true_component_bounds
    (v w:Tangent) (A B:ℝ) (vB:∀i,|v i|≤A) (wB:∀i,|w i|≤B):
    |dot v w|≤3*A*B:=by
  rw [actual_native_spin_dot_as_sum]
  calc
    _≤∑ i:Ix3,|v i*w i|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ _i:Ix3,A*B:=Finset.sum_le_sum (fun i _=>by
      rw [abs_mul]
      exact mul_le_mul (vB i) (wB i) (abs_nonneg (w i))
        (le_trans (abs_nonneg (v (0:Ix3))) (vB 0)))
    _=3*A*B:=by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc]

theorem actual_spin_the_real_switched_compact_test_at_a_face_point_has_a_polynomial_bound_in_only_its_ordinary_inward_jets
    (h:SpatialCov2) (a b c:SpaceModel→ℝ) (E J:SpaceModel→Tangent) (y:SpaceModel)
    (C:ℝ) (Cn:0≤C)
    (a0:|a y|≤C) (b0:|b y|≤C) (c0:|c y|≤C)
    (a1:∀i,|normCutSpatialPartial a y i|≤C) (b1:∀i,|normCutSpatialPartial b y i|≤C)
    (c1:∀i,|normCutSpatialPartial c y i|≤C)
    (e0:∀i,|E y i|≤C) (j0:∀i,|J y i|≤C)
    (e1:|actualHorizontalIntrinsicDivergence h E y|≤C)
    (j1:|actualHorizontalIntrinsicDivergence h J y|≤C):
    |actual_native_switch_cutoff_read h a b c E J y|≤7*C^3+4*C^2:=by
  have m:|max (a y) (b y)|≤C:=
    abs_le.mpr ⟨(abs_le.mp a0).1.trans (le_max_left _ _),max_le (abs_le.mp a0).2 (abs_le.mp b0).2⟩
  have df (i:Ix3):|actualNativeSwitchScalar a b y i|≤C:=by
    by_cases v:b y≤a y
    · simpa only [actualNativeSwitchScalar,ite_eq_left v] using a1 i
    · simpa only [actualNativeSwitchScalar,ite_eq_right v] using b1 i
  have d:|actualNativeSwitchIntrinsicDensity h a b E J y|≤3*C*C+C*C+C:=by
    unfold actualNativeSwitchIntrinsicDensity
    have q:|max (a y) (b y)*actualHorizontalIntrinsicDivergence h E y|≤C*C:=by
      rw [abs_mul];exact mul_le_mul m e1 (abs_nonneg _) Cn
    calc
      _≤|dot (actualNativeSwitchScalar a b y) (E y)+
           max (a y) (b y)*actualHorizontalIntrinsicDivergence h E y|+
           |actualHorizontalIntrinsicDivergence h J y|:=abs_add_le _ _
      _≤(|dot (actualNativeSwitchScalar a b y) (E y)|+
           |max (a y) (b y)*actualHorizontalIntrinsicDivergence h E y|)+
           |actualHorizontalIntrinsicDivergence h J y|:=
        add_le_add (abs_add_le _ _) le_rfl
      _≤_:=add_le_add (add_le_add
        (actual_spin_written_three_axis_dot_is_bounded_by_three_times_the_true_component_bounds _ _ C C df e0) q) j1
  have v (i:Ix3):|actualNativeSwitchVector a b E J y i|≤C*C+C:=by
    simp only [actualNativeSwitchVector,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (j0 i))
    rw [abs_mul]
    exact mul_le_mul m (e0 i) (abs_nonneg _) Cn
  have ce:|c y*actualNativeSwitchIntrinsicDensity h a b E J y|≤C*(3*C*C+C*C+C):=by
    rw [abs_mul]
    exact mul_le_mul c0 d (abs_nonneg _) Cn
  unfold actual_native_switch_cutoff_read
  calc
    _≤|c y*actualNativeSwitchIntrinsicDensity h a b E J y|+
           |dot (normCutSpatialPartial c y) (actualNativeSwitchVector a b E J y)|:=abs_add_le _ _
    _≤C*(3*C*C+C*C+C)+3*C*(C*C+C):=
      add_le_add ce (actual_spin_written_three_axis_dot_is_bounded_by_three_times_the_true_component_bounds _ _
        C (C*C+C) c1 v)
    _=_:=by ring

#print axioms actual_spin_written_three_axis_dot_is_bounded_by_three_times_the_true_component_bounds
#print axioms actual_spin_the_real_switched_compact_test_at_a_face_point_has_a_polynomial_bound_in_only_its_ordinary_inward_jets
end
end EMClassification.Tod3.SwitchedFlux
