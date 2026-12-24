import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_COMPACT_CUT_UNIT_GENERATOR_OWNS_ITS_CONTINUOUS_REAL_NONAFFINITY_AND_ALL_NATIVE_CONNECTION_JETS_BEFORE_ANY_OBSERVER_REPARAMETRIZATION_R4
import TOD6_OTHER_END_ACTUAL_THE_TRUE_SMOOTH_OBSERVER_COVECTOR_ON_A_FULL_ORIGINAL_NULL_ORBIT_GIVES_ITS_ACTUAL_RECIPROCAL_SPEED_A_CONTINUOUS_DERIVATIVE_AND_THE_SAME_PHYSICAL_FORMULA_IN_EACH_CHART_R2
import TOD6_OTHER_END_ACTUAL_SCALING_AND_REPARAMETRIZING_A_GENUINE_NULL_VELOCITY_CHANGES_ITS_PHYSICAL_NONAFFINITY_BY_THE_EXACT_OBSERVER_CLOCK_DERIVATIVE_R3
import TOD6_HORIZON_GENERATOR_ORIGINAL_COMPLETE_NORMALIZED_CLOCK_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The recurrence needed by the original all-real frame equation,
including its primitive for the constraint calculation, is paid by the
actual auxiliary unit flow and the smooth physical observer one-form. -/
theorem ClassificationInput.other_end_actual_reparametrized_full_raw_unit_generator_produces_its_physical_continuous_kappa_and_primitive_in_every_original_chart
    (H:ClassificationInput (M:=M) (S:=S)) (O:(q:M)→TVec q) (B:Set M)
    (hO:∀ p:M,∀ z∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime O p) z)
    (hT:∀ q∈B,H.g q (O q) (O q)<0) (c:ℝ→M×SpaceTimeModel)
    (hN:∀ t,H.OriginalNormalizedNullAt O c t) (hU:∀ t,(⟨c t⟩:OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase O B)
    (lam:(q:M)→TVec q→L[ℝ]ℝ) (hLam:∀ j:M,∀ z∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (horizonFrameWrittenCovector lam j) z)
    (hLeg:∀ t:ℝ,lam (c t).1 (c t).2≠0)
    (L:(q:M)→TVec q) (ψ:ℝ→ℝ) (hψ:∀ s:ℝ,HasDerivAt ψ ((lam (c (ψ s)).1 (c (ψ s)).2)⁻¹) s)
    (hL:∀ t:ℝ,L (c t).1=(lam (c t).1 (c t).2)⁻¹ • (c t).2) :
    let β:=fun s:ℝ => (c (ψ s)).1
    ∃ κ P:ℝ→ℝ,Continuous κ ∧ (∀ t:ℝ,HasDerivAt P (κ t) t) ∧
      ∀ s:ℝ,∀ j:M,β s∈(extChartAt STModel j).source →
        let v:=fun u:ℝ => chartForward j (β u) (L (β u))
        HasDerivAt ((extChartAt STModel j) ∘ β) (v s) s ∧
        ∃ d:SpaceTimeModel,HasDerivAt v d s ∧
          d+chartGamma (coordTensor H.g j) (extChartAt STModel j (β s)) (v s) (v s)=κ s • v s := by
  dsimp only
  obtain ⟨rawRate,hrawRate,hRaw⟩:=H.other_end_actual_every_full_physical_auxiliary_unit_null_orbit_owns_its_continuous_real_connection_recurrence
    O B hO hT c hN hU
  let a:=fun t:ℝ => (lam (c t).1 (c t).2)⁻¹
  obtain ⟨ha,hδ,hder⟩:=H.other_end_actual_original_null_flow_and_smooth_physical_covector_pay_the_reciprocal_clock_and_its_continuous_first_derivative
    O c hN lam hLam hLeg rawRate hrawRate (fun t j hj => (hRaw t j hj).2)
  let κ:=fun s:ℝ => deriv a (ψ s)+a (ψ s)*rawRate (ψ s)
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr (fun s => (hψ s).continuousAt)
  have hκ : Continuous κ := (hδ.comp hψc).add ((ha.comp hψc).mul (hrawRate.comp hψc))
  let P:=fun s:ℝ => ∫ u in (0:ℝ)..s,κ u
  have hP (s:ℝ) : HasDerivAt P (κ s) s := intervalIntegral.integral_hasDerivAt_right (hκ.intervalIntegrable 0 s)
    (hκ.continuousOn.stronglyMeasurableAtFilter isOpen_univ s (by simp)) hκ.continuousAt
  refine ⟨κ,P,hκ,hP,?_⟩
  intro s j hj
  let x:=fun t:ℝ => (phaseIn j (c t)).1
  let w:=fun t:ℝ => (phaseIn j (c t)).2
  let v:=fun t:ℝ => chartForward j (c (ψ t)).1 (L (c (ψ t)).1)
  have hE (t:ℝ) : v t=a (ψ t) • w (ψ t) :=
    (congrArg (chartForward j (c (ψ t)).1) (hL (ψ t))).trans ((chartForward j (c (ψ t)).1).map_smul _ _)
  have hD:= (hRaw (ψ s) j hj).2
  obtain ⟨d,hd,hconn⟩:=other_end_actual_native_reparametrized_null_velocity_has_nonaffinity_equal_to_clock_derivative_plus_scaled_old_coefficient
    (coordTensor H.g j) x w a ψ s (deriv a (ψ s)) (rawRate (ψ s)) hD.2 (hder (ψ s)) (hψ s)
  constructor
  · change HasDerivAt (x ∘ ψ) (v s) s
    rw [hE]
    exact hD.1.scomp s (hψ s)
  · refine ⟨d,?_,?_⟩
    · exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hE)
    · change d+chartGamma (coordTensor H.g j) (x (ψ s)) (v s) (v s)=κ s • v s
      rw [hE]
      exact hconn

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_reparametrized_full_raw_unit_generator_produces_its_physical_continuous_kappa_and_primitive_in_every_original_chart
