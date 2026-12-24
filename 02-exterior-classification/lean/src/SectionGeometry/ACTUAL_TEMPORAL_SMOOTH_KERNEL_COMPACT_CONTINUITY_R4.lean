import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Filter Function MeasureTheory Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

theorem actualS1_temporal_compact_kernel_same_integral_continuous
    {X Y E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set X) (K : Set Y) (Uo : IsOpen U) (Kc : IsCompact K)
    (μ : Measure Y) (μK : μ K<⊤) (F : X→Y→E)
    (C : ContinuousOn (Function.uncurry F) (U×ˢK)) :
    ContinuousOn (fun z=>∫ y in K,F z y ∂μ) U := by
  intro x X
  let ν := μ.restrict K
  have Km : MeasurableSet K := Kc.measurableSet
  let : IsFiniteMeasure ν := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have branches (z) (Z : z∈U) : ContinuousOn (F z) K :=
    C.comp (continuous_const.prodMk continuous_id).continuousOn (fun y Y=>⟨Z,Y⟩)
  have N : ∀ᶠ z in 𝓝[U] x,z∈U := self_mem_nhdsWithin
  have mz : ∀ᶠ z in 𝓝[U] x,AEStronglyMeasurable (F z) ν :=
    N.mono (fun z Z=>(branches z Z).aestronglyMeasurable Km)
  obtain ⟨r,r0,B⟩ := Metric.mem_nhds_iff.mp (Uo.mem_nhds X)
  have BR : closedBall x (r/2)⊆U :=
    fun z Z=>B (show z∈ball x r from (mem_closedBall.mp Z).trans_lt (half_lt_self r0))
  have HR : closedBall x (r/2)∈𝓝[U] x :=
    nhdsWithin_le_nhds (closedBall_mem_nhds x (half_pos r0))
  obtain ⟨M,HM⟩ := ((isCompact_closedBall x (r/2)).prod Kc).exists_bound_of_continuousOn
    (C.mono (fun p P=>⟨BR P.1,P.2⟩))
  have bound : ∀ᶠ z in 𝓝[U] x,∀ᵐ y ∂ν,‖F z y‖≤M := by
    filter_upwards [HR] with z Z
    filter_upwards [ae_restrict_mem Km] with y Y
    exact HM (z,y) ⟨Z,Y⟩
  have fixed : ∀ᵐ y ∂ν,ContinuousWithinAt (fun z=>F z y) U x := by
    filter_upwards [ae_restrict_mem Km] with y Y
    exact (C.comp (continuous_id.prodMk continuous_const).continuousOn (fun z Z=>⟨Z,Y⟩)) x X
  exact continuousWithinAt_of_dominated mz bound (integrable_const (μ:=ν) M) fixed

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_temporal_compact_kernel_same_integral_continuous
