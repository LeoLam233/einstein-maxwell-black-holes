import TOD2_NORM_NULL_ACTUAL_COMMON_PHASE_INPUT
import TOD2_NORM_ORIGINAL_KILLING_FULL_O2_R2

/-! Starting only from the original classification input,
either the actual uniformly timelike margin opens the later
ray region, or the entire same fixed null phase is available.
The remaining contradiction should consume the second branch. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Manifold Topology ContDiff BigOperators
noncomputable section
set_option maxRecDepth 4520
set_option maxHeartbeats 2900000
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace E S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def ClassificationInput.normActualUniformStationaryMargin
    (H : ClassificationInput (M:=M) (S:=S)) : Prop :=
  ∃δ>0,∃R,∀x:E,R≤‖x‖→
    H.g (H.selectedEnd.ι x) (H.T (H.selectedEnd.ι x)) (H.T (H.selectedEnd.ι x))≤ -δ

def ClassificationInput.normActualContinuousNullFarPhase
    (H : ClassificationInput (M:=M) (S:=S)) : Prop :=
  ∃(p:Ix4→ℝ) (δ:ℝ),p 0<0 ∧ (∑i:Ix3,(p i.succ)^2)=(p 0)^2 ∧
    0<δ ∧ δ<1 ∧ δ≤H.selectedEnd.exponent ∧
    ∃Q:E→L[ℝ]E,Function.Involutive Q ∧
      (∀u v:E,inner ℝ (Q u) (Q v)=inner ℝ u v) ∧
      ∃R≥max H.R 1,∃C>0,∀x:E,R<‖x‖→
        let a := -p 0
        let f := H.normActualNormalizedNullLapse a Q
        let b := H.normActualNormalizedNullShift a Q
        let h := H.normActualNormalizedSpatialMetric Q
        let q := normActualTransverseShiftRatio b
        let W := fun n:ℝ=>C*‖x‖^(-n-δ:ℝ)
        0<f x ∧ NormWeightedCartesianJet f 0 x (W 0) (W 1) (W 2) ∧
        (∀i:Ix3,NormWeightedCartesianJet (fun y=>b y i) (if i=2 then 1 else 0) x (W 0) (W 1) (W 2)) ∧
        (∀i j:Ix3,NormWeightedCartesianJet (fun y=>h y i j) (if i=j then 1 else 0) x (W 0) (W 1) (W 2)) ∧
        1/2≤b x (2:Ix3) ∧
        ∀i:Fin 2,NormWeightedCartesianJet (fun y=>q y i) 0 x (W 0) (W 1) (W 2)

theorem norm_original_cartesian_axis_has_unit_norm (i : Ix3) : ‖endUnitAxis i‖=1 := by
  have c := norm_actual_cartesian_axes_inner i i
  rw [real_inner_self_eq_norm_sq] at c
  rw [show (if i=i then (1:ℝ) else 0)=1 by simp] at c
  calc
    ‖endUnitAxis i‖=Real.sqrt (‖endUnitAxis i‖^2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _=1 := by rw [c];norm_num

theorem ClassificationInput.norm_original_timelike_or_exact_same_null_phase
    (H : ClassificationInput (M:=M) (S:=S)) :
    H.normActualUniformStationaryMargin ∨ H.normActualContinuousNullFarPhase := by
  obtain ⟨R,_,C,c0,p,p0,lim,A⟩ := H.norm_original_Killing_full_same_limit_O2
  let v := endUnitAxis (0:Ix3)
  have v1 : ‖v‖=1 := norm_original_cartesian_axis_has_unit_norm 0
  obtain ⟨future,causal⟩ := H.norm_original_KID_limit_is_future v v1 p p0 (lim v v1)
  have values (x:E) (hx:R+1≤‖x‖) :
      ‖H.normOriginalGlobalKillingRows x‖≤C ∧
      ‖H.normOriginalGlobalKillingRows x-p‖≤C*‖x‖^(-H.selectedEnd.exponent:ℝ) := by
    have xR : R<‖x‖ := by linarith only [hx]
    have c : 0≤C*‖x‖^(-H.selectedEnd.exponent:ℝ) :=
      mul_nonneg c0.le (Real.rpow_nonneg (norm_nonneg _) _)
    refine ⟨(pi_norm_le_iff_of_nonneg c0.le).mpr ?_,(pi_norm_le_iff_of_nonneg c).mpr ?_⟩
    · intro i
      simpa only [Real.norm_eq_abs] using ((A x xR).1 i).1
    · intro i
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using ((A x xR).1 i).2
  rcases lt_or_eq_of_le causal with strict | boundary
  · exact Or.inl (H.norm_actual_uniform_margin_from_timelike_limit p (R+1) C c0 values strict)
  · right
    let δ := min 1 H.selectedEnd.exponent/2
    have d0 : 0<δ := half_pos (lt_min_iff.mpr ⟨zero_lt_one,H.selectedEnd.af.1⟩)
    have d1 : δ<1 := by
      have J := min_le_left (1:ℝ) H.selectedEnd.exponent
      dsimp [δ]
      linarith only [J]
    have dH : δ≤H.selectedEnd.exponent := by
      have J := min_le_right (1:ℝ) H.selectedEnd.exponent
      have P := H.selectedEnd.af.1
      dsimp [δ]
      linarith only [J,P]
    refine ⟨p,δ,future,boundary,d0,d1,dH,?_⟩
    apply H.norm_original_null_same_metric_phase p (R+1) C δ c0 d0 dH future boundary values
    intro x hx
    have xR : R<‖x‖ := by linarith only [hx]
    exact ⟨(A x xR).2.1,(A x xR).2.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_original_timelike_or_exact_same_null_phase
