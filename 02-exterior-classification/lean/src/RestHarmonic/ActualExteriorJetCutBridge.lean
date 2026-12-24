import integration_tod3.RestActualNewtonFilledExterior
import integration_tod3.RestNewtonActualSubcriticalGradient
import integration_tod3.RestNewtonActualCrossingUnit

/-! Exterior estimates returned by the Newton arguments must
apply to the same original field and its first derivatives.
The artificial core costs only a finite compact constant. -/
namespace EMClassification.Tod3.RestNewton
open Set Filter Metric MeasureTheory Tod4
open scoped Topology ContDiff ENNReal
noncomputable section
set_option autoImplicit false

def RestActualExteriorFirstJetRate (w : SpaceModel→ℝ) (b : ℝ) : Prop :=
  ∃ T A,0≤A ∧
    (∀ x : SpaceModel,T<‖x‖→|w x|≤A*‖x‖^(-b)) ∧
    (∀ x : SpaceModel,T<‖x‖→∀ i : Ix3,|graphDir (endUnitAxis i) w x|≤A*‖x‖^(-b-1))

theorem rest_actual_filled_tail_same_zeroth_first
    (R : ℝ) (R0 : 0<R) (w : SpaceModel→ℝ) (x : SpaceModel) (h : 2*R<‖x‖) :
    restOuterFilledTail R w x=w x ∧
      ∀ i : Ix3,graphDir (endUnitAxis i) (restOuterFilledTail R w) x=graphDir (endUnitAxis i) w x := by
  have E := rest_actual_outer_filled_tail_same_germ R R0 w x h
  exact ⟨E.self_of_nhds,fun i=>congrArg (fun d : SpaceModel→L[ℝ]ℝ=>d (endUnitAxis i)) E.fderiv_eq⟩

theorem rest_actual_filled_tail_has_same_exterior_first_rate
    (R : ℝ) (R0 : 0<R) (w : SpaceModel→ℝ) (b : ℝ)
    (H : RestActualExteriorFirstJetRate w b) :
    RestActualExteriorFirstJetRate (restOuterFilledTail R w) b := by
  obtain ⟨T,A,A0,hw,hd⟩ := H
  refine ⟨max T (2*R),A,A0,?_,?_⟩
  · intro x hx
    rw [(rest_actual_filled_tail_same_zeroth_first R R0 w x ((le_max_right _ _).trans_lt hx)).1]
    exact hw x ((le_max_left _ _).trans_lt hx)
  · intro x hx i
    rw [(rest_actual_filled_tail_same_zeroth_first R R0 w x ((le_max_right _ _).trans_lt hx)).2 i]
    exact hd x ((le_max_left _ _).trans_lt hx) i

theorem rest_actual_original_recovers_filled_exterior_first_rate
    (R : ℝ) (R0 : 0<R) (w : SpaceModel→ℝ) (b : ℝ)
    (H : RestActualExteriorFirstJetRate (restOuterFilledTail R w) b) :
    RestActualExteriorFirstJetRate w b := by
  obtain ⟨T,A,A0,hw,hd⟩ := H
  refine ⟨max T (2*R),A,A0,?_,?_⟩
  · intro x hx
    rw [←(rest_actual_filled_tail_same_zeroth_first R R0 w x ((le_max_right _ _).trans_lt hx)).1]
    exact hw x ((le_max_left _ _).trans_lt hx)
  · intro x hx i
    rw [←(rest_actual_filled_tail_same_zeroth_first R R0 w x ((le_max_right _ _).trans_lt hx)).2 i]
    exact hd x ((le_max_left _ _).trans_lt hx) i

theorem rest_actual_global_smooth_with_exterior_C1_defines_initial_jet
    (w : SpaceModel→ℝ) (b : ℝ) (b0 : 0<b) (W : ContDiff ℝ ∞ w)
    (H : RestActualExteriorFirstJetRate w b) :
    ∃ D≥0,actualRestInitialJets w b D := by
  classical
  obtain ⟨T,A,A0,hw,hd⟩ := H
  let B := max T 1
  have B1 : 1≤B := le_max_right _ _
  obtain ⟨C,C0,c⟩ := rest_actual_whole_weight_from_continuous_finite_core w W.continuous
    B b A B1 b0.le A0 (fun x h=>hw x ((le_max_left _ _).trans_lt h))
  have dC (i : Ix3) : Continuous (graphDir (endUnitAxis i) w) := by
    have h := W.fderiv_right (m:=0) (by simp)
    exact (h.clm_apply contDiff_const).continuous
  have E (i : Ix3) : ∃ D≥0,∀ x : SpaceModel,|graphDir (endUnitAxis i) w x|≤D*(1+‖x‖)^(-(b+1)) := by
    exact rest_actual_whole_weight_from_continuous_finite_core _ (dC i) B (b+1) A B1
      (by linarith only [b0]) A0 (fun x h=>by
        rw [show -(b+1)= -b-1 by ring]
        exact hd x ((le_max_left _ _).trans_lt h) i)
  choose D D0 hD using E
  let L := C+∑ i,D i
  have L0 : 0≤L := add_nonneg C0 (Finset.sum_nonneg (fun i _=>D0 i))
  have CD : C≤L := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>D0 i))
  have DD (i : Ix3) : D i≤L :=
    (Finset.single_le_sum (fun i _=>D0 i) (Finset.mem_univ i)).trans (le_add_of_nonneg_left C0)
  refine ⟨L,L0,b0,L0,W,?_,?_⟩
  · intro x hx
    refine (c x).trans (mul_le_mul CD ?_ (Real.rpow_nonneg (by positivity) _) L0)
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) (by linarith) (neg_nonpos.mpr b0.le)
  · intro x hx i
    refine (hD i x).trans (mul_le_mul (DD i) ?_ (Real.rpow_nonneg (by positivity) _) L0)
    rw [show -(b+1)= -b-1 by ring]
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) (by linarith) (by linarith only [b0])

theorem rest_actual_exterior_rate_at_smaller_positive_exponent
    (w : SpaceModel→ℝ) (b p : ℝ) (h : p≤b) (H : RestActualExteriorFirstJetRate w b) :
    RestActualExteriorFirstJetRate w p := by
  obtain ⟨T,A,A0,hu,hd⟩ := H
  refine ⟨max T 1,A,A0,?_,?_⟩
  · intro x hx
    have r1 := ((le_max_right T 1).trans_lt hx).le
    exact (hu x ((le_max_left _ _).trans_lt hx)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le r1 (by linarith only [h])) A0)
  · intro x hx i
    have r1 := ((le_max_right T 1).trans_lt hx).le
    exact (hd x ((le_max_left _ _).trans_lt hx) i).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le r1 (by linarith only [h])) A0)

theorem rest_actual_initial_global_Jet_reads_exterior
    (w : SpaceModel→ℝ) (b A : ℝ) (W : actualRestInitialJets w b A) :
    RestActualExteriorFirstJetRate w b := by
  exact ⟨1,A,W.2.1,fun x h=>W.2.2.2.1 x h.le,fun x h=>W.2.2.2.2 x h.le⟩

#print axioms rest_actual_filled_tail_same_zeroth_first
#print axioms rest_actual_global_smooth_with_exterior_C1_defines_initial_jet
#print axioms rest_actual_exterior_rate_at_smaller_positive_exponent
end
end EMClassification.Tod3.RestNewton