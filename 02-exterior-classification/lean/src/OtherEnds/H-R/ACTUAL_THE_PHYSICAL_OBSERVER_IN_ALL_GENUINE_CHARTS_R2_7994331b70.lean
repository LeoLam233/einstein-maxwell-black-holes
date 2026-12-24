import TOD6_OTHER_END_ACTUAL_THE_PHYSICAL_OBSERVER_NORMALIZED_GENERATOR_IS_ITSELF_A_THIRD_TRANSPORTED_SLOT_OF_THE_SAME_SMOOTH_AUTONOMOUS_FRAME_FIELD_ON_THE_ORIGINAL_MARKED_PHASE_SPACE
import TOD6_HORIZON_ACTUAL_GENUINE_PHASE_LOCAL_CONTINUITY_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_COVECTOR_WRITTEN_READ_R3
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤:ENat):WithTop ENat) M]
  [IsManifold CutModel ((⊤:ENat):WithTop ENat) S]

def ClassificationInput.realOrdinaryKappaRead (H:ClassificationInput (M:=M) (S:=S))
    (lam:(x:M)→TVec x→L[ℝ]ℝ) (j q:M) (k:TVec q) : ℝ :=
  let x:=(extChartAt STModel j) q
  let v:=chartForward j q k
  show ℝ from -(horizonGeneratorCovectorDerivative (coordTensor H.g j) (horizonFrameWrittenCovector lam j) x v v)

/-- On the rough compact native tangent set use only chart reads, never
differentiate the marked set. Where the physical scalar is realized in
all charts one diagonal observable is continuous on the whole compact set. -/
theorem ClassificationInput.other_end_actual_all_actual_diagonal_observer_kappa_readings_of_a_compact_marked_null_family_are_bounded_by_one_number
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P]
    (φ:P→OriginalHorizonPhase M) (hφ:Continuous φ) (a:P→ℝ) (ha:Continuous a)
    (lam:(q:M)→TVec q→L[ℝ]ℝ)
    (hLam:∀ j:M,∀ z∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (horizonFrameWrittenCovector lam j) z)
    (hSame:∀ t:P,∃ ρ:ℝ,∀ j:M,(φ t).raw.1∈(extChartAt STModel j).source →
      ρ=H.realOrdinaryKappaRead lam j (φ t).raw.1 (a t • (φ t).raw.2)) :
    ∃ f:P→ℝ,Continuous f ∧ ∃ C>0,(∀ t:P,|f t|≤C) ∧
      ∀ t:P,∀ j:M,(φ t).raw.1∈(extChartAt STModel j).source →
        H.realOrdinaryKappaRead lam j (φ t).raw.1 (a t • (φ t).raw.2)=f t := by
  let b:=fun t:P => (φ t).raw.1
  let k:=fun t:P => (φ t).raw.2
  let R:=fun j:M => fun t:P => H.realOrdinaryKappaRead lam j (b t) (a t • k t)
  let f:=fun t:P => R (b t) t
  have hAgree (t:P) (j:M) (hj:b t∈(extChartAt STModel j).source) : R j t=f t := by
    obtain ⟨ρ,hρ⟩:=hSame t
    exact (hρ j hj).symm.trans (hρ (b t) (mem_extChartAt_source _))
  have hb : Continuous b := original_horizon_phase_base_continuous.comp hφ
  have hF : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro t
    let j:=b t
    let e:=extChartAt STModel j
    let x:=fun s:P => e (b s)
    let v:=fun s:P => chartForward j (b s) (a s • k s)
    let Λ:=horizonFrameWrittenCovector lam j
    let G:=coordTensor H.g j
    have hj : b t∈e.source := mem_extChartAt_source j
    have hRead:=(H.original_horizon_phase_chart_read_continuousAt j (φ t) hj).comp (f:=φ) hφ.continuousAt
    have hx : ContinuousAt x t := hRead.fst
    have hv : ContinuousAt v t := by
      apply (ha.continuousAt.smul hRead.snd).congr_of_eventuallyEq
      exact Filter.Eventually.of_forall (fun s:P => (chartForward j (b s)).map_smul (a s) (k s))
    have hQ : ContDiffAt ℝ ∞ Λ (x t) := hLam j _ (e.map_source hj)
    have hΓ : ContinuousAt (chartGamma G) (x t) := (actualChartGamma_smooth H.g H.g_smooth H.lorentz j).continuousOn.continuousAt
      ((isOpen_extChartAt_target j).mem_nhds (e.map_source hj))
    have hQ1 : ContDiffAt ℝ (1+1) Λ (x t) := hQ.of_le (by simp)
    have hD := ((hQ1.fderiv_right_succ.continuousAt.comp (f:=x) hx).clm_apply hv).clm_apply hv
    have hC := (hQ.continuousAt.comp hx).clm_apply (((hΓ.comp hx).clm_apply hv).clm_apply hv)
    have hR : ContinuousAt (R j) t := (hD.sub hC).neg
    apply hR.congr_of_eventuallyEq
    filter_upwards [hb.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source j).mem_nhds hj)] with q hq
    exact (hAgree q j hq).symm
  obtain ⟨C,hC⟩:=(isCompact_range (continuous_abs.comp hF)).bddAbove
  refine ⟨f,hF,max C 1,zero_lt_one.trans_le (le_max_right _ _),?_,hAgree⟩
  intro t
  exact (hC ⟨t,rfl⟩).trans (le_max_left _ _)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_all_actual_diagonal_observer_kappa_readings_of_a_compact_marked_null_family_are_bounded_by_one_number
