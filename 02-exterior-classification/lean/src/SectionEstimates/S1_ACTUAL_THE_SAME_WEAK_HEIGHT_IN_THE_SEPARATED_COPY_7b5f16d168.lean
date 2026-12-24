import TOD4_TOD5_S1_ACTUAL_TWO_STRUCTURED_LOCAL_WEAK_ROOMS_GLUE_IN_THE_REAL_OPEN_BASE_SPAN_AT_THE_SAME_ORIGINAL_ANCHOR_R2

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

set_option maxHeartbeats 3200000 in
/-- Compare two genuine times of the same original structured
vertical, without choosing a new lift of the common basepoint.
Both times are read relative to the same original anchor.
Nonreturn makes their actual time difference a valid short
flow parameter in the same separated copy. -/
theorem ActualS1ShortClosedWeakRoom.actual_same_true_short_vertical_moves_between_any_two_of_its_own_working_heights
    {U : Set X} {φ : ℝ×X→X} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r}
    {τ : X→ℝ} {e : Y→Quotient (actualS1ShortLocalFlowSetoid U φ r A)} {D : Set Y} {P F E : Set X}
    (W : ActualS1ShortClosedWeakRoom U φ r A τ e D P F E)
    (y : Y) (Y₀ : y∈W.O) (s t : ℝ) (S : s∈W.J) (T : t∈W.J) :
    t-s∈Icc (-r) r∧φ (t-s,W.f s y)=W.f t y := by
  obtain ⟨aU,_⟩ := W.repr y Y₀
  obtain ⟨sU,_,sR,sEq⟩ := W.motion y Y₀ s S
  obtain ⟨tU,_,tR,tEq⟩ := W.motion y Y₀ t T
  have inv := A.reverse (W.f W.a y) aU (W.f s y) sU (s-W.a) sR sEq
  have invR : -(s-W.a)∈Icc (-r) r := ⟨by linarith only [sR.2],by linarith only [sR.1]⟩
  have comp := A.compose (W.f s y) sU (W.f W.a y) aU (W.f t y) tU
    (-(s-W.a)) invR (t-W.a) tR inv tEq
  have eq : -(s-W.a)+(t-W.a)=t-s := by ring
  rw [eq] at comp
  have big : t-s∈Icc (-(2*r)) (2*r) :=
    ⟨by linarith only [sR.2,tR.1],by linarith only [sR.1,tR.2]⟩
  have sm := abs_lt.mp (A.nonreturn (W.f s y) sU (W.f t y) tU (t-s) big comp)
  exact ⟨⟨sm.1.le,sm.2.le⟩,comp⟩

set_option maxHeartbeats 4900000 in
/-- The actual retained weak section is continuous on the
closed visible side. Following it by the small, varying true
height difference to a cap preserves continuity in the
separated label space. This is stronger than continuity
of its ambient projection and is needed to retain the
correct original face in an open label buffer. -/
theorem ActualS1ShortClosedWeakRoom.actual_same_weak_centre_pushes_every_continuous_working_cap_into_its_original_labelled_copy
    {U : Set X} {φ : ℝ×X→X} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r}
    {τ : X→ℝ} {e : Y→Quotient (actualS1ShortLocalFlowSetoid U φ r A)} {D : Set Y} {P F E : Set X}
    (W : ActualS1ShortClosedWeakRoom U φ r A τ e D P F E)
    (K : Set Y) (KC : K⊆closure D∩W.O)
    (p : Y→ℝ) (pC : ContinuousOn p K)
    (hJ : ∀ y∈K,W.h y∈W.J) (pJ : ∀ y∈K,p y∈W.J) :
    ContinuousOn (fun y=>W.f (p y) y) K := by
  let δ : K→ℝ := fun y=>p y-W.h y
  have dC : Continuous δ := continuousOn_iff_continuous_domRestrict.mp (pC.sub (W.hC.mono KC))
  have gC : Continuous (fun y : K=>W.γ y) :=
    continuousOn_iff_continuous_domRestrict.mp (W.γC.mono KC)
  have step (y : K) := W.actual_same_true_short_vertical_moves_between_any_two_of_its_own_working_heights
    y.val (KC y.property).2 (W.h y.val) (p y.val) (hJ y.val y.property) (pJ y.val y.property)
  let β (y : K) : Icc (-r) r × U := (⟨δ y,(step y).1⟩,W.γ y)
  have B : Continuous β := (dC.subtype_mk (fun y=>(step y).1)).prodMk gC
  have C := A.joint.comp B
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply C.congr
  intro y
  change φ (δ y,(W.γ y.val).val)=W.f (p y.val) y.val
  rw [(W.contact y.val (KC y.property)).1]
  exact (step y).2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.ActualS1ShortClosedWeakRoom.actual_same_true_short_vertical_moves_between_any_two_of_its_own_working_heights
#print axioms EMClassification.Tod4.ActualS1ShortClosedWeakRoom.actual_same_weak_centre_pushes_every_continuous_working_cap_into_its_original_labelled_copy
