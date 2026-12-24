import TOD6_OTHER_END_ACTUAL_THE_PHYSICAL_OBSERVER_NONAFFINITY_READ_FROM_THE_DIAGONAL_COVECTOR_JET_OF_ONE_COMPACT_ORIGINAL_MARKED_PHASE_SET_HAS_ONE_ABSOLUTE_BOUND_IN_ALL_GENUINE_CHARTS_R2
import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_COMPACT_ORDINARY_FUTURE_UNIT_FLOW_PAYS_ITS_OWN_OBSERVER_CLOCK_KAPPA_PRIMITIVE_AND_ENTIRE_PHYSICAL_ORTHONORMAL_FRAME_ON_EACH_OF_ITS_GENERATORS_R3
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤:ENat):WithTop ENat) M]
  [IsManifold CutModel ((⊤:ENat):WithTop ENat) S]

theorem ClassificationInput.other_end_actual_all_chart_normalized_orbit_rate_equals_its_genuine_observer_diagonal_reading
    (H:ClassificationInput (M:=M) (S:=S)) (β:ℝ→M) (hβ:Continuous β) (L:(q:M)→TVec q)
    (lam:(q:M)→TVec q→L[ℝ]ℝ) (hLam:∀ j:M,∀ z∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (horizonFrameWrittenCovector lam j) z)
    (hOne:∀ t:ℝ,lam (β t) (L (β t))=1) (κ:ℝ→ℝ)
    (hRad:∀ s:ℝ,∀ j:M,β s∈(extChartAt STModel j).source →
      let v:=fun t:ℝ => chartForward j (β t) (L (β t))
      HasDerivAt ((extChartAt STModel j) ∘ β) (v s) s ∧
      ∃ d:SpaceTimeModel,HasDerivAt v d s ∧
        d+chartGamma (coordTensor H.g j) (extChartAt STModel j (β s)) (v s) (v s)=κ s • v s) :
    ∀ s:ℝ,∀ j:M,β s∈(extChartAt STModel j).source → κ s=H.realOrdinaryKappaRead lam j (β s) (L (β s)) := by
  intro s j hj
  let e:=extChartAt STModel j
  let x:=e ∘ β
  let v:=fun t:ℝ => chartForward j (β t) (L (β t))
  let Q:=horizonFrameWrittenCovector lam j
  have hOne' : ∀ᶠ t:ℝ in 𝓝 s,Q (x t) (v t)=1 := by
    filter_upwards [hβ.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source j).mem_nhds hj)] with t ht
    exact (horizon_frame_written_covector_physical_read lam j (β t) ht (L (β t))).trans (hOne t)
  obtain ⟨hx,d,hd,hR⟩:=hRad s j hj
  exact (other_end_actual_true_radical_normalized_velocity_is_a_third_slot_of_the_native_carried_frame_equation
    (coordTensor H.g j) Q x v s (κ s) d hx hd ((hLam j _ (e.map_source hj)).differentiableAt (by simp)) hOne' hR).1

/-- The bound is independent of the starting marked phase, of the
chart, and of all positive and negative clock times. It is a bound
on the genuine kappa that enters the affine-time escape estimate. -/
theorem ClassificationInput.other_end_actual_complete_ordinary_frame_flow_pays_a_single_compact_nonaffinity_for_every_time_and_no_extra_bound
    (H:ClassificationInput (M:=M) (S:=S)) (A:Set (OriginalHorizonPhase M)) (hA:IsCompact A)
    (flow:A→ℝ→A) (hFlow:H.OwnsOrdinaryPhysicalFrameFlow A flow) :
    let b:=fun t:A => t.val.raw.1
    let k:=fun t:A => t.val.raw.2
    ∃ (W L:(q:M)→TVec q) (a f:A→ℝ) (C:ℝ),Continuous a ∧ Continuous f ∧ 0<C ∧
      (∀ t:A,0<a t ∧ L (b t)=a t • k t ∧ |f t|≤C) ∧
      let lam:=fun q:M => -(H.g q (W q))
      (∀ t:A,∀ j:M,b t∈(extChartAt STModel j).source → H.realOrdinaryKappaRead lam j (b t) (L (b t))=f t) ∧
      ∀ x:A,∃ ψ P:ℝ→ℝ,ψ 0=0 ∧ Surjective ψ ∧ (∀ s:ℝ,HasDerivAt ψ (a (flow x (ψ s))) s) ∧
        let y:=fun s:ℝ => flow x (ψ s)
        let β:=fun s:ℝ => b (y s)
        range β=range (fun s:ℝ => b (flow x s)) ∧ (∀ s:ℝ,HasDerivAt P (f (y s)) s) ∧
        ∀ s:ℝ,∀ j:M,β s∈(extChartAt STModel j).source →
          let v:=fun t:ℝ => chartForward j (β t) (L (β t))
          HasDerivAt ((extChartAt STModel j) ∘ β) (v s) s ∧
          ∃ d:SpaceTimeModel,HasDerivAt v d s ∧
            d+chartGamma (coordTensor H.g j) (extChartAt STModel j (β s)) (v s) (v s)=f (y s) • v s := by
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let b:=fun t:A => t.val.raw.1
  let k:=fun t:A => t.val.raw.2
  obtain ⟨W,L,a,ha,_,_,hLam,hScale,hDyn⟩:=hFlow
  let lam:=fun q:M => -(H.g q (W q))
  have hSwap (j:M) (t:A) : H.realOrdinaryKappaRead lam j (b t) (L (b t))=
      H.realOrdinaryKappaRead lam j (b t) (a t • k t) := congrArg (H.realOrdinaryKappaRead lam j (b t)) (hScale t).2.1
  have hAg (t:A) : ∃ ρ:ℝ,∀ j:M,b t∈(extChartAt STModel j).source → ρ=H.realOrdinaryKappaRead lam j (b t) (a t • k t) := by
    obtain ⟨ψ,_,_,_,hβ,hβ₀,_,κ,_,_,_,hRad,_,_⟩:=hDyn t
    let β:=fun s:ℝ => b (flow t (ψ s))
    have hTime:=H.other_end_actual_all_chart_normalized_orbit_rate_equals_its_genuine_observer_diagonal_reading
      β hβ L lam hLam (fun s => (hScale (flow t (ψ s))).2.2.1) κ hRad
    refine ⟨κ 0,?_⟩
    intro j hj
    have hh : β 0∈(extChartAt STModel j).source := (congrArg (fun q:M => q∈(extChartAt STModel j).source) hβ₀).mpr hj
    exact (hTime 0 j hh).trans ((congrArg (fun q:M => H.realOrdinaryKappaRead lam j q (L q)) hβ₀).trans (hSwap j t))
  obtain ⟨f,hf,C,hC,hBound,hRead⟩:=H.other_end_actual_all_actual_diagonal_observer_kappa_readings_of_a_compact_marked_null_family_are_bounded_by_one_number
    (fun t:A => t.val) continuous_subtype_val a ha lam hLam hAg
  have hK (t:A) (j:M) (hj:b t∈(extChartAt STModel j).source) := (hSwap j t).trans (hRead t j hj)
  refine ⟨W,L,a,f,C,ha,hf,hC,fun t => ⟨(hScale t).1,(hScale t).2.1,hBound t⟩,hK,?_⟩
  intro x
  obtain ⟨ψ,hψ₀,hOnto,hclock,hβ,_,hRange,κ,P,_,hP,hRad,_,_⟩:=hDyn x
  let y:=fun s:ℝ => flow x (ψ s)
  let β:=fun s:ℝ => b (y s)
  have hTime:=H.other_end_actual_all_chart_normalized_orbit_rate_equals_its_genuine_observer_diagonal_reading
    β hβ L lam hLam (fun s => (hScale (y s)).2.2.1) κ hRad
  have hκ (s:ℝ) : κ s=f (y s) := (hTime s (β s) (mem_extChartAt_source _)).trans (hK (y s) (β s) (mem_extChartAt_source _))
  refine ⟨ψ,P,hψ₀,hOnto,hclock,hRange,fun s => (hP s).congr_deriv (hκ s),?_⟩
  intro s j hj
  rw [← hκ s]
  exact hRad s j hj

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_all_chart_normalized_orbit_rate_equals_its_genuine_observer_diagonal_reading
#print axioms EMClassification.ClassificationInput.other_end_actual_complete_ordinary_frame_flow_pays_a_single_compact_nonaffinity_for_every_time_and_no_extra_bound
