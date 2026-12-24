import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Compact joint parameters suffice for differentiation under the
integral on the fixed original dependency, with no regularity
of the physical path value beyond its fixed finite measure. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology
noncomputable section

theorem actualS1_temporal_compact_kernel_same_frechet_derivative
    {X Y E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set X) (K : Set Y) (Uo : IsOpen U) (Kc : IsCompact K)
    (μ : Measure Y) (μK : μ K<⊤) (F : X→Y→E) (DF : X→Y→X→L[ℝ]E)
    (C : ContinuousOn (Function.uncurry F) (U×ˢK))
    (CQ : ContinuousOn (Function.uncurry DF) (U×ˢK))
    (H : ∀ x∈U,∀ y∈K,HasFDerivAt (fun z=>F z y) (DF x y) x)
    (x : X) (xU : x∈U) :
    HasFDerivAt (fun z=>∫ y in K,F z y ∂μ) (∫ y in K, DF x y ∂μ) x := by
  let ν := μ.restrict K
  have Km : MeasurableSet K := Kc.measurableSet
  let : IsFiniteMeasure ν := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have branches (z : X) (Z : z∈U) : ContinuousOn (F z) K :=
    C.comp (continuous_const.prodMk continuous_id).continuousOn (fun y Y=>⟨Z,Y⟩)
  have derivBranch : ContinuousOn (DF x) K :=
    CQ.comp (continuous_const.prodMk continuous_id).continuousOn (fun y Y=>⟨xU,Y⟩)
  have ix : Integrable (F x) ν := by
    have I : IntegrableOn (F x) K ν := (branches x xU).integrableOn_compact Kc
    simpa only [IntegrableOn,ν,Measure.restrict_restrict Km,inter_self] using I
  have mz : ∀ᶠ z in 𝓝 x,AEStronglyMeasurable (F z) ν :=
    (Uo.eventually_mem xU).mono (fun z Z=>(branches z Z).aestronglyMeasurable Km)
  have dx : AEStronglyMeasurable (DF x) ν := derivBranch.aestronglyMeasurable Km
  obtain ⟨r,r0,B⟩ := Metric.mem_nhds_iff.mp (Uo.mem_nhds xU)
  have BR : closedBall x (r/2)⊆U :=
    fun z Z=>B (show z∈ball x r from (mem_closedBall.mp Z).trans_lt (half_lt_self r0))
  have HR : closedBall x (r/2)∈𝓝 x := closedBall_mem_nhds x (half_pos r0)
  obtain ⟨M,HM⟩ := ((isCompact_closedBall x (r/2)).prod Kc).exists_bound_of_continuousOn
    (CQ.mono (fun p P=>⟨BR P.1,P.2⟩))
  have bound : ∀ᵐ y ∂ν,∀ z∈closedBall x (r/2),‖DF z y‖≤M := by
    filter_upwards [ae_restrict_mem Km] with y Y z Z
    exact HM (z,y) ⟨Z,Y⟩
  have diff : ∀ᵐ y ∂ν,∀ z∈closedBall x (r/2),HasFDerivAt (fun w=>F w y) (DF z y) z := by
    filter_upwards [ae_restrict_mem Km] with y Y z Z
    exact H z (BR Z) y Y
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le HR mz ix dx bound
    (integrable_const (μ:=ν) M) diff

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_temporal_compact_kernel_same_frechet_derivative