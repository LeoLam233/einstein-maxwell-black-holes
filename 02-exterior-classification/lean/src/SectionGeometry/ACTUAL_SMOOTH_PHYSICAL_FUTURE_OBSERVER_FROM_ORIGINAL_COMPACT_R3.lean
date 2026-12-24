import TOD4_S1_ACTUAL_ORIGINAL_CONSTANT_OBSERVER_TRUE_FUTURE_ROOM_R3
import TOD4_S1_ACTUAL_FINITE_COMPACT_NATIVE_CLOCK_ROOM_CUTOFF_RESTRICTED_INDEX

open Set Filter Function TopologicalSpace
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 1200000 in
/-- The original continuous time orientation itself produces a
genuine smooth physical auxiliary observer on a compact buffer,
using finitely many true native cutoffs. Beyond that buffer its
value may vanish; no global timelike guess is required. -/
theorem ClassificationInput.actualS1_original_compact_produces_own_smooth_future_observer
    (H : ClassificationInput (M:=M) (S:=S)) (K : Set M) (KC : IsCompact K) :
    ∃ V : (x : M)→TVec x,
      (∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z) ∧
      ∀ x∈K,FutureTimelike H.g H.timeDirection x (V x) := by
  classical
  choose O u Oo pO src fu using fun p : K=>H.actualS1_original_chart_constant_observer_is_future_near_center p.val
  obtain ⟨N,χ,χs,cover,_⟩ :=
    Tod4.actualS1_original_compact_has_finite_native_observation_with_centers_inside K KC O Oo pO src
  let J := {p // p∈N}
  let f : J→(x : M)→TVec x :=
    fun j=>actualS1CutoffOfPhysicalConstantObserver j.val.val (χ j) (u j.val)
  let V : (x : M)→TVec x := fun x=>∑ j : J,f j x
  refine ⟨V,?_ ,?_⟩
  · intro p z Z
    have E : writtenTime V p=(fun y=>∑ j : J,writtenTime (f j) p y) := by
      funext y
      change chartForward p ((extChartAt STModel p).symm y)
        (∑ j : J,f j ((extChartAt STModel p).symm y))=_
      rw [map_sum]
      rfl
    rw [E]
    apply ContDiffAt.sum
    intro j _
    exact H.actualS1_same_supported_chart_observer_has_all_native_smooth_reads j.val.val (χ j)
      (u j.val) (χs j).1 ((χs j).2.2.1.trans (src j.val)) p z Z
  · intro x X
    change FutureTimelike H.g H.timeDirection x (∑ j : J,χ j x • chartBackward j.val.val x (u j.val))
    apply H.actualS1_same_original_future_weighted_finite_sum x Finset.univ
      (fun j=>χ j x) (fun j=>chartBackward j.val.val x (u j.val))
    · exact fun j _=>((χs j).2.2.2 x).1
    · intro j _ Z
      exact fu j.val x ((χs j).2.2.1 (subset_tsupport _ Z.ne'))
    · obtain ⟨j,W⟩ := cover x X
      exact ⟨j,Finset.mem_univ _,W.symm ▸ zero_lt_one⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_compact_produces_own_smooth_future_observer

