import RAY_ACTUAL_FLIGHT_R2
import GEODESIC_ACTUAL_SPRAY_UNIQUENESS_R2

/-! A completed metric and the original positive-side metric transport
the same connection through the actual smooth writing map, right up
to an ordinary positive-axis launch. No metric identification on the
unphysical side of that axis is needed. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem gnc_actual_connection_of_true_open_written_isometry
    {G F:Cov2} {f:E→E} {x:E}
    (g:MetricConnectionAt G x) (h:MetricConnectionAt F (f x))
    (gJ:MetricJetAt G x) (hJ:MetricJetAt F (f x))
    (gd:(G x).det≠0) (hd:(F (f x)).det≠0)
    (surj:Surjective (fderiv ℝ f x))
    (nondeg:∀ u v:E,(∀ w,chartB F (f x) w u=chartB F (f x) w v)→u=v)
    (iso:WrittenIsometryAt G F f x) :
    ConnectionMap G F f x := by
  apply connection_of_diagonal iso.smooth g h
  intro v
  apply nondeg
  intro w
  obtain ⟨u,hu⟩:=surj w
  have A := iso.spray_pair gJ gd hJ hd h.symm u v
  have B := iso.pair u (chartGamma G x v v)
  rw [chartGamma_geodesic,map_neg,neg_neg] at A
  rw [←hu]
  exact A.trans B.symm

theorem gnc_actual_connection_closed_side_from_same_open_metric
    {G F:Cov2} {f:E→E} {O Q:Set E} (openO:IsOpen O) (openQ:IsOpen Q)
    (QO:Q⊆O) (sm:ContDiffOn ℝ ∞ f O)
    (g:∀ x∈O,MetricConnectionAt G x) (h:∀ x∈O,MetricConnectionAt F (f x))
    (gJ:RegularWrittenMetric G O)
    (hJ:∀x∈O,MetricJetAt F (f x)∧(F (f x)).det≠0)
    (surj:∀x∈Q,Surjective (fderiv ℝ f x))
    (nondeg:∀x∈Q,∀ u v:E,(∀ w,chartB F (f x) w u=chartB F (f x) w v)→u=v)
    (iso:∀ x∈Q,∀u v,immersionMetric F f x u v=chartB G x u v)
    {x:E} (xO:x∈O) (xQ:x∈closure Q) :
    ConnectionMap G F f x := by
  have onQ (z:E) (zQ:z∈Q) : ConnectionMap G F f z := by
    have zO:=QO zQ
    exact gnc_actual_connection_of_true_open_written_isometry (g z zO) (h z zO) (gJ z zO).1
      (hJ z zO).1 (gJ z zO).2.1 (hJ z zO).2 (surj z zQ) (nondeg z zQ)
      ⟨((sm z zO).contDiffAt (openO.mem_nhds zO)).of_le (by simp),
        (openQ.eventually_mem zQ).mono iso⟩
  intro u v
  let d:=fun z=>fderiv ℝ f z
  let d₂:=fun z=>fderiv ℝ d z
  have C := (sm x xO).contDiffAt (openO.mem_nhds xO)
  have Cd : ContDiffAt ℝ ∞ d x := C.fderiv_right (by simp)
  have Cd₂ : ContDiffAt ℝ ∞ d₂ x := Cd.fderiv_right (by simp)
  have U : ContinuousAt (fun z=>d z u) x := Cd.continuousAt.clm_apply continuousAt_const
  have V : ContinuousAt (fun z=>d z v) x := Cd.continuousAt.clm_apply continuousAt_const
  have UV : ContinuousAt (fun z=>d₂ z u v) x :=
    (Cd₂.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  have γF : ContinuousAt (fun z=>chartGamma F (f z)) x :=
    (h x xO).Γ.continuousAt.comp C.continuousAt
  have γFuv : ContinuousAt (fun z=>chartGamma F (f z) (d z u) (d z v)) x :=
    (γF.clm_apply U).clm_apply V
  have γG :ContinuousAt (fun z=>chartGamma G z u v) x :=
    (((g x xO).Γ.continuousAt).clm_apply continuousAt_const).clm_apply continuousAt_const
  have Rt : ContinuousAt (fun z=>d z (chartGamma G z u v)) x := Cd.continuousAt.clm_apply γG
  have Lt : ContinuousAt (fun z=>d₂ z u v+chartGamma F (f z) (d z u) (d z v)) x := UV.add γFuv
  have EQ : (fun z=>d₂ z u v+chartGamma F (f z) (d z u) (d z v)) =ᶠ[𝓝[Q] x]
      (fun z=>d z (chartGamma G z u v)) := (show ∀ᶠ z in 𝓝[Q] x,z∈Q from self_mem_nhdsWithin).mono (fun z hz=>onQ z hz u v)
  have : NeBot (𝓝[Q] x) := mem_closure_iff_nhdsWithin_neBot.mp xQ
  exact tendsto_nhds_unique Lt.continuousWithinAt (Rt.continuousWithinAt.congr' EQ.symm)

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_connection_of_true_open_written_isometry
#print axioms EMClassification.WedgeEdge.gnc_actual_connection_closed_side_from_same_open_metric
