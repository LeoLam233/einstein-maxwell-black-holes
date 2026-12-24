import TOD6_OTHER_END_ACTUAL_A_COMPACT_FLOW_OF_GENUINE_AUXILIARY_UNIT_FUTURE_HORIZON_PHASES_IS_A_CLOSED_ONE_TO_ONE_REALIZATION_OVER_ITS_OWN_VISIBLE_SPACETIME_SET_R4
import TOD6_OTHER_END_ACTUAL_GENUINE_NORMALIZED_NULL_ORBITS_ARE_CONTINUOUS_IN_THE_MARKED_PHYSICAL_PHASE_TOPOLOGY_WITHOUT_A_PRODUCT_TOPOLOGY_ASSUMPTION
import TOD6_OTHER_END_ACTUAL_THE_FULL_COMPACT_FAMILY_OF_PHYSICAL_AUXILIARY_UNIT_NULL_PHASES_CHOOSES_ITS_OWN_SMOOTH_FUTURE_OBSERVER_AND_ONE_BOUNDED_POSITIVE_OBSERVER_CLOCK_R2
import TOD6_OTHER_END_ACTUAL_THE_GENUINE_SMOOTH_FUTURE_OBSERVER_GIVES_THE_SAME_SMOOTH_PHYSICAL_DUAL_COVECTOR_IN_EVERY_ACTUAL_HORIZON_FRAME_CHART_R2
import TOD6_HORIZON_GENERATOR_ORIGINAL_COMPLETE_NORMALIZED_CLOCK_R2
open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

variable [MeasurableSpace M] [BorelSpace M]
/-- Descent to the same physical spacetime set and complete reparametrization.
The observer one-form is defined smoothly on spacetime; the generator only
needs its true values over the compact set. The new complete orbit has
exactly the old image (no closure or Hausdorff substitute). -/
theorem ClassificationInput.other_end_actual_original_compact_generator_pays_its_own_observer_dual_speed_and_complete_normalized_clock
    [T2Space M] (H:ClassificationInput (M:=M) (S:=S)) (O:(p:M)→TVec p) (B:Set M)
    (A:Set (OriginalHorizonPhase M)) (hA:IsCompact A) (hU:A⊆H.originalAuxUnitNullPhysicalPhase O B)
    (flow:A→ℝ→A) (hId:∀ x:A,flow x 0=x)
    (hFlow:∀ x:A,∀ t:ℝ,H.OriginalNormalizedNullAt O (fun s:ℝ => (flow x s).val.raw) t)
    (hHP:∀ x:A,x.val.raw.1∈H.HplusClosed ∧ x.val.raw.1∈chronoFuture H.g H.timeDirection H.saturatedEnd) :
    let b:=fun x:A => x.val.raw.1
    let k:=fun x:A => x.val.raw.2
    ∃ (W L:(q:M)→TVec q) (a:A→ℝ),(∀ x:A,FutureTimelike H.g H.timeDirection (b x) (W (b x))) ∧
      (∀ p:M,∀ u∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime W p) u) ∧
      Continuous a ∧ (∀ x:A,0<a x ∧ L (b x)=a x • k x) ∧
      (∀ p:M,∀ z∈(extChartAt STModel p).target,
        ContDiffAt ℝ ∞ (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) p) z) ∧
      (∀ x:A,H.g (b x) (L (b x)) (L (b x))=0 ∧ H.g (b x) (L (b x)) (W (b x))= -1 ∧
        (-(H.g (b x) (W (b x)))) (L (b x))=1) ∧
      ∀ x:A,∃ ψ:ℝ→ℝ,Continuous ψ ∧ ψ 0=0 ∧ Surjective ψ ∧ (∀ t:ℝ,HasDerivAt ψ (a (flow x (ψ t))) t) ∧
        let β:=fun t:ℝ => b (flow x (ψ t))
        Continuous β ∧ β 0=b x ∧ range β=range (fun t:ℝ => b (flow x t)) ∧
        ∀ t:ℝ,∀ j:M,β t∈(extChartAt STModel j).source →
          HasDerivAt ((extChartAt STModel j) ∘ β) (chartForward j (β t) (L (β t))) t := by
  dsimp only
  classical
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let b:=fun x:A => x.val.raw.1
  let k:=fun x:A => x.val.raw.2
  obtain ⟨hb,hInj,_,_⟩:=H.other_end_actual_compact_ordinary_unit_phase_flow_has_injective_closed_spacetime_projection
    O B A hA hU flow hId (fun x => hFlow x 0) hHP
  obtain ⟨W,hF,hW,hScale,C,hC,hSlots⟩:=H.other_end_actual_compact_physical_null_phase_family_pays_its_own_smooth_observer_and_strict_positive_bounded_normalization
    (fun x:A => x.val) continuous_subtype_val O B (fun x => hU x.property)
  let a:=fun x:A => (-1:ℝ)/H.g (b x) (k x) (W (b x))
  let L:=fun q:M => if h:q∈range b then a (Classical.choose h) • k (Classical.choose h) else 0
  have hL (x:A) : L (b x)=a x • k x := by
    have hx : b x∈range b := ⟨x,rfl⟩
    have hY : Classical.choose hx=x := hInj (Classical.choose_spec hx)
    dsimp only [L]
    simp only [hx,↓reduceDIte,hY]
  refine ⟨W,L,a,hF,hW,hScale,fun x => ⟨(hSlots x).1,hL x⟩,
    H.other_end_actual_negative_metric_dual_of_a_genuine_smooth_observer_is_smooth_in_every_frame_chart W hW,?_,?_⟩
  · intro x
    rw [hL]
    exact (hSlots x).2.2
  · intro x
    let y:=flow x
    have hy : Continuous y :=
      (H.other_end_actual_normalized_null_orbit_is_continuous_in_its_genuine_tangent_phase O
        (fun t:ℝ => (y t).val) (hFlow x)).subtype_mk _
    have hs : Continuous (fun t:ℝ => a (y t)) := hScale.comp hy
    obtain ⟨ψ,hψ,h₀,hOnto,_,hD⟩:=horizon_original_complete_normalized_generator_clock
      (fun t:ℝ => a (y t)) hs C hC (fun t => (hSlots (y t)).1) (fun t => (hSlots (y t)).2.1)
    let β:=fun t:ℝ => b (y (ψ t))
    have he : β 0=b x := by change b (flow x (ψ 0))=b x;rw [h₀,hId]
    refine ⟨ψ,hψ,h₀,hOnto,hD,hb.comp (hy.comp hψ),he,hOnto.range_comp (fun t:ℝ => b (y t)),?_⟩
    intro t j hj
    have hd:=((hFlow x (ψ t)).2 j hj).fst
    change HasDerivAt (fun s:ℝ => (extChartAt STModel j) (b (y s))) (chartForward j (b (y (ψ t))) (k (y (ψ t)))) (ψ t) at hd
    change HasDerivAt ((fun s:ℝ => (extChartAt STModel j) (b (y s))) ∘ ψ)
      (chartForward j (b (y (ψ t))) (L (b (y (ψ t))))) t
    have hh := (congrArg (chartForward j (b (y (ψ t)))) (hL (y (ψ t)))).trans
      ((chartForward j (b (y (ψ t)))).map_smul (a (y (ψ t))) (k (y (ψ t))))
    exact (hd.scomp t (hD t)).congr_deriv hh.symm

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_compact_generator_pays_its_own_observer_dual_speed_and_complete_normalized_clock
