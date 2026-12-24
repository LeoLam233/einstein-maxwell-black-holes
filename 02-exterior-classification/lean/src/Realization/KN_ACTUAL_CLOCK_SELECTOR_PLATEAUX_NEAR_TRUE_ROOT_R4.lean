import TOD2_REALIZATION_KN_ACTUAL_SPHERICAL_COLLARS_HAUSDORFF_R7
import TOD2_REALIZATION_KN_ACTUAL_OUTER_NORMALIZED_GLOBAL_CUT_CLOCK_R2

/-! A single exterior-time selector chooses the correct true
observer in each closed root chart. The radial correction tends
to negative infinity, so on a neighborhood of each bounded
actual signed time the selector is exactly the required sign. -/
namespace EMClassification.KNConverse
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

def knActualExteriorClockObserverSelector : ℝ→ℝ := fun t=>Real.smoothTransition ((t+1)/2)

theorem kn_actual_BL_exterior_clock_observer_selector_properties :
    let χ:=knActualExteriorClockObserverSelector
    ContDiff ℝ ∞ χ∧(∀t,0≤χ t∧χ t≤1)∧
      (∀t,t≤ -1→χ t=0)∧(∀t,1≤t→χ t=1) := by
  intro χ
  refine ⟨Real.smoothTransition.contDiff.comp (by fun_prop),?_,?_,?_⟩
  · intro t
    exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · intro t h
    exact Real.smoothTransition.zero_of_nonpos (by linarith only [h])
  · intro t h
    exact Real.smoothTransition.one_of_one_le (by linarith only [h])

theorem kn_actual_clock_selector_is_exact_near_every_true_bounded_root_time
    (P:Parameters) (σ:Bool) (B:ℝ) :
    ∃ δ > 0, ∀ (w r : ℝ), |w| < B → r ∈ Ioo (outer P) (outer P + δ) →
      knActualExteriorClockObserverSelector (w-knCollarSign σ*originalKNExteriorClockCorrection P r)=
        if σ then 1 else 0 := by
  obtain ⟨δ,d,Q⟩:=kn_actual_clock_correction_runs_to_negative_infinity P (-B-1)
  refine ⟨δ,d,fun w r W X=>?_⟩
  have a : -B<w := (abs_lt.mp W).1
  have b : w<B := (abs_lt.mp W).2
  have h:=Q r X.1 X.2
  cases σ
  · simp [knCollarSign]
    exact kn_actual_BL_exterior_clock_observer_selector_properties.2.2.1 _
      (by linarith only [b,h])
  · simp [knCollarSign]
    exact kn_actual_BL_exterior_clock_observer_selector_properties.2.2.2 _
      (by linarith only [a,h])

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_BL_exterior_clock_observer_selector_properties
#print axioms EMClassification.KNConverse.kn_actual_clock_selector_is_exact_near_every_true_bounded_root_time
