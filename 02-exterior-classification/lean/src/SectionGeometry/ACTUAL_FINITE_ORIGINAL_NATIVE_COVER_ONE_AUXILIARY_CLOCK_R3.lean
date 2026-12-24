import TOD4_S1_ACTUAL_RETURNING_NATIVE_CHART_AE_DERIVATIVE
import TOD4_S1_ACTUAL_ROUGH_CURVE_TRUE_AUXILIARY_SPEED_RECHART
import TOD4_S1_ACTUAL_NATIVE_DERIVATIVE_LENGTH_MEASURABLE_GLOBAL_CLOCK

open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold Interval
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Patching the genuine auxiliary speeds across a finite physical
native cover: chart agreement is produced from the original rechart
derivative on the same event, and measurability and a.e. differentiability
are produced on every active open time. No chart-glue hypothesis is
required. -/
theorem ClassificationInput.actualS1_finite_original_native_cover_produces_one_actual_auxiliary_clock
    (H : ClassificationInput (M:=M) (S:=S)) (V : (p : M)→TVec p)
    {I : Type*} [Fintype I] (p : I→M) (U : I→Set ℝ) (Uo : ∀ i,IsOpen (U i))
    (b : ℝ→M) (BC : Continuous b)
    (src : ∀ i t,t∈U i→b t∈(extChartAt STModel (p i)).source)
    (W : I→Set SpaceTimeModel)
    (within : ∀ i,MapsTo ((extChartAt STModel (p i))∘b) (U i) (W i))
    (aux : ∀ i,ContinuousOn (H.originalAuxiliaryNullMetric V (p i)) (W i))
    (L : ∀ i,∃ C : NNReal,LipschitzOnWith C ((extChartAt STModel (p i))∘b) (U i))
    (c C : ℝ) (c0 : 0<c) (cC : c≤C) :
    let e := fun i=>(extChartAt STModel (p i))∘b
    let v := fun i t=>Real.sqrt (H.originalAuxiliaryNullMetric V (p i) (e i t)
      (deriv (e i) t) (deriv (e i) t))
    (∀ᵐ t ∂(volume : Measure ℝ),∀ i,t∈U i→c≤v i t ∧ v i t≤C) →
    ∃ ρ : ℝ→ℝ,Measurable ρ ∧
      (∀ᵐ t ∂(volume : Measure ℝ),∀ i,t∈U i→ρ t=v i t) ∧
      let F := fun t=>∫ s in (0:ℝ)..t,ρ s
      F 0=0 ∧ StrictMono F ∧ (∀ a b,a≤b→F b-F a=∫ s in a..b,ρ s) ∧
      ∃ ψ : ℝ→ℝ,LipschitzWith ⟨c⁻¹,inv_nonneg.mpr c0.le⟩ ψ ∧
        (∀ t,ψ (F t)=t) ∧ (∀ t,F (ψ t)=t) ∧ (∀ t,0≤ψ t↔0≤t) := by
  classical
  intro e v cap
  let g := fun (i : I) (t : ℝ)=>H.originalAuxiliaryNullMetric V (p i) (e i t)
  let A := fun i=>(U i).piecewise (g i) (fun _=>0)
  let w := fun i t=>Real.sqrt (A i t (deriv (e i) t) (deriv (e i) t))
  have um (i : I) : MeasurableSet (U i) := (Uo i).measurableSet
  have AC (i : I) : ContinuousOn (g i) (U i) :=
    (aux i).comp ((continuousOn_extChartAt (p i)).comp BC.continuousOn
      (fun t T=>src i t T)) (within i)
  have wm (i : I) : Measurable (w i) :=
    Tod4.actualS1_native_auxiliary_derivative_speed_measurable (A i) (e i)
      ((AC i).measurable_piecewise continuous_const.continuousOn (um i))
  have eqW (i : I) (t : ℝ) (T : t∈U i) : w i t=v i t := by
    simp only [w,A,Set.piecewise_eq_of_mem _ _ _ T,g,v]
  have aed (i : I) : ∀ᵐ t ∂(volume : Measure ℝ),t∈U i→DifferentiableAt ℝ (e i) t := by
    obtain ⟨K,KL⟩ := L i
    exact Tod4.actualS1_same_native_chart_return_times_ae_differentiable (e i) (U i) (Uo i) K KL
  have gluePhysical : ∀ᵐ t ∂(volume : Measure ℝ),∀ i j,t∈U i→t∈U j→w i t=w j t := by
    filter_upwards [ae_all_iff.mpr aed] with t D i j Ti Tj
    rw [eqW i t Ti,eqW j t Tj]
    exact (H.actualS1_same_rough_physical_curve_aux_speed_rechart V (p i) (p j) b t BC.continuousAt
      (src i t Ti) (src j t Tj) (D i Ti)).2.symm
  have B : ∀ᵐ t ∂(volume : Measure ℝ),∀ i,t∈U i→c≤w i t ∧ w i t≤C := by
    filter_upwards [cap] with t P i T
    rw [eqW i t T]
    exact P i T
  obtain ⟨ρ,ρM,ρv,integ,Fzero,Fmono,ψ,ψL,ψl,ψr,ψpos⟩ :=
    Tod4.actualS1_finite_native_speeds_produce_actual_global_arclength_clock U w um wm c C c0 cC gluePhysical B
  refine ⟨ρ,ρM,?_,Fzero,Fmono,?_,ψ,ψL,ψl,ψr,ψpos⟩
  · filter_upwards [ρv] with t A i T
    exact (A i T).trans (eqW i t T)
  · intro a b
    have P := intervalIntegral.integral_add_adjacent_intervals (integ 0 a) (integ a b)
    intro _ab
    linarith only [P]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_finite_original_native_cover_produces_one_actual_auxiliary_clock
