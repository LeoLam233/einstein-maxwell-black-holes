import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import integration_tod3.SpinActualSpatialVolumeAtlas

namespace EMClassification.Tod4
open Set Filter Function Metric
open EMClassification.Tod3.SpinClifford
open scoped Topology BoundedContinuousFunction
noncomputable section

variable {B : Type*} [TopologicalSpace B]

/-- One compact original domain picks one uniform limit. The varying
event reads of any further subcollection then see this same height,
even though its finite-base labels need not stay fixed. -/
theorem c30rLead14_uniform_height_limit_reads_the_actual_moving_event
    (u : ℕ→B→ᵇℝ) (w : B→ᵇℝ) (W : Tendsto u atTop (𝓝 w))
    (i : ℕ→ℕ) (I : Tendsto i atTop atTop) (q : ℕ→B) (x : B)
    (Q : Tendsto q atTop (𝓝 x)) (a : ℝ)
    (h : Tendsto (fun k=>u (i k) (q k)) atTop (𝓝 a)) :
    w x=a := by
  have E : Continuous (fun z : (B→ᵇℝ)×B=>z.1 z.2) := continuous_eval
  have J := E.continuousAt.tendsto.comp ((W.comp I).prodMk_nhds Q)
  exact tendsto_nhds_unique J h

theorem c30rLead14_native_chart_slopes_and_height_price_give_one_uniform_original_limit
    [CompactSpace B] (A : ActualSpatialMetricAtlas B) (u : ℕ→B→ᵇℝ)
    (a b : ℝ) (height : ∀ k x,u k x∈Icc a b)
    (slope : ∀ x : B,∃ c : ℝ, 0≤c ∧
      ∀ᶠ y in 𝓝 x,∀ k,‖u k y-u k x‖≤c*‖A.chart x y-A.chart x x‖) :
    ∃ w : B→ᵇℝ,∃ i : ℕ→ℕ,StrictMono i ∧ Tendsto (u∘i) atTop (𝓝 w) := by
  let K : Set (B→ᵇℝ) := range u
  have H : Equicontinuous ((↑) : K→B→ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε ε₀
    obtain ⟨c,c₀,C⟩ := slope x
    have a : Tendsto (fun y=>A.chart x y) (𝓝 x) (𝓝 (A.chart x x)) :=
      ((A.chart x).continuousAt (A.memSource x)).tendsto
    have d : Tendsto (fun y=>c*‖A.chart x y-A.chart x x‖) (𝓝 x) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x:=c)).mul ((a.sub (tendsto_const_nhds (x:=A.chart x x))).norm)
    filter_upwards [C,d.eventually_lt_const ε₀] with y Y D
    intro f
    rcases f with ⟨f,F⟩
    obtain ⟨n,rfl⟩ := F
    change dist (u n x) (u n y)<ε
    rw [dist_comm,dist_eq_norm]
    exact lt_of_le_of_lt (Y n) D
  have Kc := BoundedContinuousFunction.arzela_ascoli (Icc a b) isCompact_Icc K
    (fun f x F=>by obtain ⟨n,rfl⟩ := F; exact height n x) H
  obtain ⟨w,_,i,I,W⟩ := Kc.tendsto_subseq (x:=u) (fun n=>subset_closure (mem_range_self n))
  exact ⟨w,i,I,W⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_uniform_height_limit_reads_the_actual_moving_event
#print axioms EMClassification.Tod4.c30rLead14_native_chart_slopes_and_height_price_give_one_uniform_original_limit
