import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A compact-box derivative-under-the-integral receipt for the
actual radial two-form primitive. Joint continuity on the box
supplies the dominating derivative, not a separate bound premise. -/
namespace EMClassification.Tod3.StationaryPrimitive
open Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem actual_interval_derivative_compact_box
    (F : E→ℝ→B) (G : E→ℝ→E→L[ℝ] B) (x : E) (r : ℝ) (hr : 0<r)
    (hF : ContinuousOn (fun p : E×ℝ=>F p.1 p.2) (Metric.closedBall x r ×ˢ Icc 0 1))
    (hG : ContinuousOn (fun p : E×ℝ=>G p.1 p.2) (Metric.closedBall x r ×ˢ Icc 0 1))
    (hD : ∀ y ∈ Metric.ball x r,∀ t ∈ Icc (0:ℝ) 1,HasFDerivAt (fun z=>F z t) (G y t) y) :
    HasFDerivAt (fun y=>∫ t in (0:ℝ)..1,F y t) (∫ t in (0:ℝ)..1,G x t) x := by
  have HFG (y : E) (hy : y ∈ Metric.closedBall x r) :
      ContinuousOn (F y) (Icc (0:ℝ) 1) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨hy,ht⟩)
  have HGG : ContinuousOn (G x) (Icc (0:ℝ) 1) :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht=>⟨Metric.mem_closedBall_self hr.le,ht⟩)
  have hc : IsCompact (Metric.closedBall x r ×ˢ Icc (0:ℝ) 1) :=
    (isCompact_closedBall x r).prod isCompact_Icc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hG
  have ha : (0:ℝ)≤1 := zero_le_one
  have measF (y : E) (hy : y ∈ Metric.closedBall x r) :
      AEStronglyMeasurable (F y) (volume.restrict (Ι (0:ℝ) 1)) := by
    have hi : IntervalIntegrable (F y) volume 0 1 :=
      (HFG y hy).intervalIntegrable_of_Icc ha
    simpa only [uIoc_of_le ha] using hi.aestronglyMeasurable
  have intF : IntervalIntegrable (F x) volume 0 1 :=
    (HFG x (Metric.mem_closedBall_self hr.le)).intervalIntegrable_of_Icc ha
  have measG : AEStronglyMeasurable (G x) (volume.restrict (Ι (0:ℝ) 1)) := by
    have hi : IntervalIntegrable (G x) volume 0 1 := HGG.intervalIntegrable_of_Icc ha
    simpa only [uIoc_of_le ha] using hi.aestronglyMeasurable
  have h0 : ∀ᶠ y in 𝓝 x,AEStronglyMeasurable (F y) (volume.restrict (Ι (0:ℝ) 1)) :=
    (show ∀ᶠ y in 𝓝 x,y∈Metric.ball x r from Metric.ball_mem_nhds x hr).mono
      (fun y hy=>measF y (Metric.ball_subset_closedBall hy))
  have hioc : Ι (0:ℝ) 1 ⊆ Icc (0:ℝ) 1 := by
    rw [uIoc_of_le ha]
    exact Ioc_subset_Icc_self
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound:=fun _=>C)
    (Metric.ball_mem_nhds x hr) h0 intF measG
    (Filter.Eventually.of_forall (fun t ht y hy=>hC (y,t) ⟨Metric.ball_subset_closedBall hy,hioc ht⟩))
    intervalIntegrable_const (Filter.Eventually.of_forall (fun t ht y hy=>hD y hy t (hioc ht)))

#print axioms actual_interval_derivative_compact_box
end
end EMClassification.Tod3.StationaryPrimitive

