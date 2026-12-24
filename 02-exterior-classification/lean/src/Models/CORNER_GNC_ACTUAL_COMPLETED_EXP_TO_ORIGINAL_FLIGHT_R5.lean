import TOD2_CORNER_GNC_ACTUAL_CLOSED_SIDE_CONNECTION_FROM_TRUE_PULL_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_EXP_PHASE_R3

/-! Transport the whole actual completed unit arc to one original
physical phase. It uses the same connection on the open side and its
unique continuous read at the positive launch axis. The endpoint is
the very same original exponential, not a new continuation in M. -/
namespace EMClassification.WedgeEdge
open Set Filter Function GeodesicPath ClassificationInput
open scoped ContDiff Topology Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem gnc_actual_positive_side_unit_arc_pays_original_flight
    (H:ClassificationInput (M:=M) (S:=S)) (p:M)
    {G:Cov2} {O Q:Set E} {z:E} (A:ActualChartIVP G O z)
    {U:GeodesicState} (uD:U∈A.domain)
    (f:E→E) (openO:IsOpen O) (openQ:IsOpen Q) (QO:Q⊆O)
    (F:ContDiffOn ℝ ∞ f O) (fO:MapsTo f O (extChartAt STModel p).target)
    (g:∀ x∈O,MetricConnectionAt G x) (gJ:RegularWrittenMetric G O)
    (surj:∀x∈Q,Surjective (fderiv ℝ f x))
    (iso:∀ x∈Q,∀u v,immersionMetric (coordTensor H.g p) f x u v=chartB G x u v)
    (side:∀t∈Icc (0:ℝ) 1,(A.unitArc U t).1∈closure Q) :
    H.Flight 1 (phaseOut p (stateMap f U)) (phaseOut p (stateMap f (A.unitArc U 1))) ∧
      H.actualExpBase (phaseOut p (stateMap f U))=(extChartAt STModel p).symm (f (A.exp U)) := by
  let Gp:=coordTensor H.g p
  let e:=extChartAt STModel p
  have gp (x:E) (xO:x∈O) : MetricConnectionAt Gp (f x) :=
    actualMetricConnectionAt H.g H.g_smooth H.lorentz p _ (fO xO)
  have gj (x:E) (xO:x∈O) : MetricJetAt Gp (f x)∧(Gp (f x)).det≠0 :=
    ⟨actualMetricJetAt H.g H.g_smooth p _ (fO xO),
      actualWrittenMetric_det_ne_zero H.g H.lorentz p _ (fO xO)⟩
  have nd (x:E) (xQ:x∈Q) (u v:E)
      (N:∀w,chartB Gp (f x) w u=chartB Gp (f x) w v) : u=v := by
    have h:=fO (QO xQ)
    apply H.chartNondegenerate p (e.map_target h)
    intro w
    rw [e.right_inv h]
    exact N _
  let c:=fun t=>stateMap f (A.unitArc U t)
  let C:=phaseOut p∘c
  have fl : H.Flight 1 (phaseOut p (stateMap f U)) (phaseOut p (stateMap f (A.unitArc U 1))) := by
    refine ⟨zero_le_one,C,?_,rfl,?_⟩
    · change phaseOut p (stateMap f (A.unitArc U 0))=_
      rw [A.unitArc_zero]
    · intro t ht
      have ht' : t∈Icc (-1:ℝ) 1 := ⟨(by norm_num : (-1:ℝ)≤0).trans ht.1,ht.2⟩
      obtain ⟨zO,zD⟩:=A.unitArc_true uD t ht'
      have e0 : (c t).1∈e.target := fO zO
      have fs : ContDiffAt ℝ (1+1) f (A.unitArc U t).1 :=
        ((F _ zO).contDiffAt (openO.mem_nhds zO)).of_le (by simp)
      have Conn := gnc_actual_connection_closed_side_from_same_open_metric openO openQ QO F
        g gp gJ gj surj nd iso zO (side t ht)
      have J:=stateMap_jet fs zD rfl
      rw [ConnectionMap.spray Conn] at J
      exact H.geoAt_out e0 J
  refine ⟨fl,?_⟩
  have B:=congrArg Prod.fst (H.actualExpPhase_eq_of_true_flight fl)
  change H.actualExpBase (phaseOut p (stateMap f U))=e.symm (f (A.unitArc U 1).1) at B
  rwa [A.unitArc_one uD] at B

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_positive_side_unit_arc_pays_original_flight
