import RAY_ACTUAL_FLIGHT_IN_CAUSAL_R3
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

namespace ClassificationInput

theorem actual_null_flight_preserves_the_strict_orientation_of_the_original_time_covector_in_either_time_direction
    {H:ClassificationInput (M:=M) (S:=S)} {c:ℝ→M×SpaceTimeModel}{s:ℝ}
    (hc:∀r∈Icc (0:ℝ) s,H.GeoAt c r)(hs:0≤s)
    (en:H.flightEnergy (c s)=0)(ne:H.flightDirection (c s)≠0):
    ∀r∈Icc (0:ℝ) s,H.flightEnergy (c r)=0 ∧ 0<H.flightDirection (c r)*H.flightDirection (c s):=by
  have nz:(c s).2≠0:=by
    intro hv;apply ne
    let B:ChartBilinear:=H.g (c s).1
    change B (c s).2 (H.timeDirection (c s).1)=0
    let T:SpaceTimeModel:=H.timeDirection (c s).1
    change B (c s).2 T=0
    have h₀:B (c s).2=0:=(congrArg (fun w:SpaceTimeModel=>B w) hv).trans (map_zero B)
    exact (congrArg (fun j:SpaceTimeModel→L[ℝ]ℝ=>j T) h₀).trans rfl
  have ee(r:ℝ)(hr:r∈Icc (0:ℝ) s):H.flightEnergy (c r)=0:=(energy_constant_on_flight hc hr).trans en
  have non(r:ℝ)(hr:r∈Icc (0:ℝ) s):H.flightDirection (c r)≠0:=by
    intro eq
    have pos:=actualLorentz_nullPerp_nonnegative H.g H.lorentz (c r).1 (c r).2 (H.timeDirection (c r).1) (geodesic_velocity_nonzero_on_flight hc nz hr) (ee r hr) eq
    exact (not_lt_of_ge pos) (H.timelike_direction (c r).1)
  have ct:ContinuousOn (fun r=>H.flightDirection (c r)) (Icc 0 s):=fun r h=>(hc r h).direction_continuous.continuousWithinAt
  intro r hr
  refine ⟨ee r hr,?_⟩
  rcases lt_or_gt_of_ne ne with neg|pos
  · exact mul_pos_of_neg_of_neg (actual_interval_sign ct non (right_mem_Icc.mpr hs) neg r hr) neg
  · have nn(u:ℝ)(hu:u∈Icc (0:ℝ) s): -(H.flightDirection (c u))≠0:=neg_ne_zero.mpr (non u hu)
    have neg:-(H.flightDirection (c s))<0:=neg_neg_of_pos pos
    have yes:=actual_interval_sign ct.neg nn (right_mem_Icc.mpr hs) neg r hr
    exact mul_pos (neg_neg_iff_pos.mp yes) pos
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_null_flight_preserves_the_strict_orientation_of_the_original_time_covector_in_either_time_direction
