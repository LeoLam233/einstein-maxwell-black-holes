import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TOD6_ACTUAL_STATIONARY_EXP
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actual_constant_time_derivative_pays_both_endpoints_of_the_same_open_clock_interval
    (f:ℝ→ℝ) (a b c:ℝ) (h:∀t∈Ioo a b,HasDerivAt f c t)
    {s t:ℝ} (hs:s∈Ioo a b) (ht:t∈Ioo a b) : f t=f s+(t-s)*c:=by
  have incr (x y:ℝ) (hx:x∈Ioo a b) (hy:y∈Ioo a b) (lt:x<y): f y=f x+(y-x)*c:=by
    have inc:Icc x y⊆Ioo a b:=fun w hw=>⟨lt_of_lt_of_le hx.1 hw.1,lt_of_le_of_lt hw.2 hy.2⟩
    have cont:ContinuousOn f (Icc x y):=fun w hw=>(h w (inc hw)).continuousAt.continuousWithinAt
    obtain ⟨w,_,eq⟩:=exists_hasDerivAt_eq_slope f (fun _=>c) lt cont
      (fun z hz=>h z (inc ⟨hz.1.le,hz.2.le⟩))
    have e:c*(y-x)=f y-f x:=(eq_div_iff (sub_ne_zero.mpr lt.ne')).mp eq
    nlinarith
  rcases lt_trichotomy s t with st|st|st
  · exact incr s t hs ht st
  · simp [st]
  · have rev:=incr t s ht hs st
    nlinarith
end
end EMClassification
#print axioms EMClassification.actual_constant_time_derivative_pays_both_endpoints_of_the_same_open_clock_interval
