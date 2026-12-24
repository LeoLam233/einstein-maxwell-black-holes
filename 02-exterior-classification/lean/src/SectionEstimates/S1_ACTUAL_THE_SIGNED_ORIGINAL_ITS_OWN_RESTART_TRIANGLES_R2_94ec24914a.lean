import TOD4_TOD5_S1_ACTUAL_TRUE_VERTICAL_MOTIONS_ON_THE_SEPARATED_THICKENING_PASTE_BY_SAME_INVERSE_ROOM_ODE_GERMS
import TOD4_S1_ACTUAL_TEMPORAL_LOCAL_FLOW_TRIANGLE_SAME_FIELD_R3

open Set Filter Function Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- A genuine source chart reads both true normalized motions
near any coincidence of their original separated source values.
The times need not agree: one motion may have already run before
the other is started. -/
def ActualS1RestartVerticalGerm {X : Type*} [TopologicalSpace X]
    (W : Set X) (R : ℝ) (Φ : X×ℝ→X) : Prop :=
  ∀ x∈W,∀ y∈W,∀ a∈Ioo (-R) R,∀ b∈Ioo (-R) R,Φ (x,a)=Φ (y,b)→
    ∃ e : OpenPartialHomeomorph X SpaceTimeModel,∃ Z : SpaceTimeModel→SpaceTimeModel,
      Φ (x,a)∈e.source ∧ ContDiffAt ℝ 1 Z (e (Φ (x,a))) ∧
      (∀ᶠ u in 𝓝 a,Φ (x,u)∈e.source ∧
        HasDerivAt (fun v=>e (Φ (x,v))) (Z (e (Φ (x,u)))) u) ∧
      (∀ᶠ u in 𝓝 b,Φ (y,u)∈e.source ∧
        HasDerivAt (fun v=>e (Φ (y,v))) (Z (e (Φ (y,u)))) u)

set_option maxHeartbeats 1700000 in
/-- Two restarted arcs are the same on the available shared
interval. Their real affine clocks and original source are
preserved across the entire route through different physical
boxes. No complete ambient flow is used. -/
theorem actualS1_original_pasted_signed_vertical_has_restarts_on_its_real_short_clock
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (W : Set X) (R r : ℝ) (r0 : 0<r) (rR : 3*r≤R)
    (Φ : X×ℝ→X) (C : ContinuousOn Φ (W×ˢIcc (-R) R))
    (zero : ∀ x∈W,Φ (x,0)=x) (native : ActualS1RestartVerticalGerm W R Φ) :
    ∀ x∈W,∀ y∈W,∀ a∈Icc (-r) r,Φ (x,a)=y→∀ b∈Icc (-r) r,
      Φ (x,a+b)=Φ (y,b) := by
  intro x X y Y a A E b B
  let I := Ioo (-(2*r)) (2*r)
  have Io : IsOpen I := isOpen_Ioo
  have Ic : IsPreconnected I := isPreconnected_Ioo
  have I0 : (0:ℝ)∈I := ⟨by linarith only [r0],by positivity⟩
  have IB : b∈I := ⟨by linarith only [r0,B.1],by linarith only [r0,B.2]⟩
  let f (u : ℝ) := Φ (x,a+u)
  let g (u : ℝ) := Φ (y,u)
  have L (u : ℝ) (U : u∈I) : a+u∈Ioo (-R) R :=
    ⟨by linarith only [rR,A.1,U.1],by linarith only [rR,A.2,U.2]⟩
  have N (u : ℝ) (U : u∈I) : u∈Ioo (-R) R :=
    ⟨by linarith only [r0,rR,U.1],by linarith only [r0,rR,U.2]⟩
  have fC : ContinuousOn f I := C.comp
    (continuous_const.prodMk (continuous_const.add continuous_id)).continuousOn
    (fun u U=>⟨X,Ioo_subset_Icc_self (L u U)⟩)
  have gC : ContinuousOn g I := C.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun u U=>⟨Y,Ioo_subset_Icc_self (N u U)⟩)
  have base : f 0=g 0 := by dsimp only [f,g]; rw [add_zero,E,zero y Y]
  refine actualS1_true_vertical_arcs_on_separated_source_are_unique_from_same_projection_inverse_ode_germ
    I Io Ic f g fC gC ?_ 0 I0 base IB
  intro u U same
  obtain ⟨e,Z,F,ZS,P,Q⟩ := native x X y Y (a+u) (L u U) u (N u U) same
  refine ⟨e,Z,F,ZS,?_⟩
  have shift : Tendsto (fun v : ℝ=>a+v) (𝓝 u) (𝓝 (a+u)) :=
    (continuous_const.add continuous_id).continuousAt
  filter_upwards [shift.eventually P,Q] with v H J
  have HD : HasDerivAt (fun w : ℝ=>a+w) 1 v := (hasDerivAt_id v).const_add a
  have K := H.2.scomp v HD
  refine ⟨H.1,J.1,?_,J.2⟩
  simpa only [one_smul,Function.comp_def,f] using K

theorem actualS1_original_pasted_signed_vertical_reverses_in_same_source
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (W : Set X) (R r : ℝ) (r0 : 0<r) (rR : 3*r≤R)
    (Φ : X×ℝ→X) (C : ContinuousOn Φ (W×ˢIcc (-R) R))
    (zero : ∀ x∈W,Φ (x,0)=x) (native : ActualS1RestartVerticalGerm W R Φ)
    (x : X) (X₀ : x∈W) (y : X) (Y : y∈W) (a : ℝ) (A : a∈Icc (-r) r) (E : Φ (x,a)=y) :
    Φ (y,-a)=x := by
  have B : -a∈Icc (-r) r := ⟨neg_le_neg A.2,by simpa only [neg_neg] using neg_le_neg A.1⟩
  have D := actualS1_original_pasted_signed_vertical_has_restarts_on_its_real_short_clock
    W R r r0 rR Φ C zero native x X₀ y Y a A E (-a) B
  rw [add_neg_cancel,zero x X₀] at D
  exact D.symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_pasted_signed_vertical_has_restarts_on_its_real_short_clock
#print axioms EMClassification.Tod4.actualS1_original_pasted_signed_vertical_reverses_in_same_source

