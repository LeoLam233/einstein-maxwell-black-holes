import TOD6_HORIZON_GENERATOR_ACTUAL_TRANSPORT_PHASE_CHARTS_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

structure GeneratorTransportAt (c : ℝ → (M × SpaceTimeModel) × SpaceTimeModel)
    (t : ℝ) : Prop where
  geo : H.GeoAt (Prod.fst ∘ c) t
  written : ∀ p : M, (c t).1.1 ∈ (extChartAt STModel p).source →
    HasDerivAt (generatorTransportIn p ∘ c)
      (generatorTransportVector (coordTensor H.g p) (generatorTransportIn p (c t))) t

theorem generator_transportAt_of_true_written (p : M)
    {f : ℝ → GeneratorTransportState} {t : ℝ}
    (hp : (f t).1.1 ∈ (extChartAt STModel p).target)
    (hf : HasDerivAt f (generatorTransportVector (coordTensor H.g p) (f t)) t) :
    H.GeneratorTransportAt (generatorTransportOut p ∘ f) t := by
  let c := generatorTransportOut p ∘ f
  have hp' : (c t).1.1 ∈ (extChartAt STModel p).source :=
    (extChartAt STModel p).map_target hp
  have hg : H.GeoAt (Prod.fst ∘ c) t := H.geoAt_out hp hf.fst
  refine ⟨hg,?_⟩
  intro q hq
  let F := H.rechart p q
  have hIso := H.rechart_iso hp' hq
  have hConn := H.rechart_connection hp' hq
  have hP : phaseIn p (c t).1 = (f t).1 := phaseIn_out p hp
  have hQ : phaseIn q (c t).1 = stateMap F (f t).1 := by
    rw [← hP]
    exact (H.rechart_state hp' hq).symm
  have hPos : F (f t).1.1 ∈ (extChartAt STModel q).target := by
    rw [← (show (stateMap F (f t).1).1 = F (f t).1.1 from rfl),← hQ]
    exact (extChartAt STModel q).map_source hq
  have hP₁ := congrArg Prod.fst hP
  change extChartAt STModel p (c t).1.1 = (f t).1.1 at hP₁
  rw [hP₁] at hIso hConn
  have hM := actualMetricConnectionAt H.g H.g_smooth H.lorentz p (f t).1.1 hp
  have hM' := actualMetricConnectionAt H.g H.g_smooth H.lorentz q (F (f t).1.1) hPos
  let g := coordTensor H.g p
  let g' := coordTensor H.g q
  have hx : HasDerivAt (fun s => (f s).1.1) (f t).1.2 t := hf.fst.fst
  have hK : HasDerivAt (fun s => (f s).2)
      (-chartGamma g (f t).1.1 (f t).1.2 (f t).2) t := hf.snd
  obtain ⟨D,hJet,hD⟩ := horizon_generator_covariant_vector_rechart_jet g g'
    hIso.smooth hConn hM hM' hx hK
  rw [neg_add_cancel,map_zero] at hD
  have hD' : D = -chartGamma g' (F (f t).1.1) (fderiv ℝ F (f t).1.1 (f t).1.2)
      (fderiv ℝ F (f t).1.1 (f t).2) := eq_neg_of_add_eq_zero_left hD
  have he : generatorTransportIn q (c t) = generatorTransportRechart F (f t) := by
    rw [← H.generator_transport_rechart_values p q hp' hq]
    rw [show generatorTransportIn p (c t) = f t from generator_transport_in_out p (f t) hp]
  have hEv : (fun s => (generatorTransportIn q (c s)).2) =ᶠ[𝓝 t]
      (fun s => fderiv ℝ F (f s).1.1 (f s).2) := by
    have hc : ContinuousAt (fun s => (c s).1.1) t := hg.cont
    have hct : ContinuousAt (fun s => (f s).1.1) t := hx.continuousAt
    filter_upwards [hc.eventually ((isOpen_extChartAt_source p).mem_nhds hp'),
      hc.eventually ((isOpen_extChartAt_source q).mem_nhds hq),
      hct.eventually ((isOpen_extChartAt_target p).mem_nhds hp)] with s hpS hqS hps
    have h := H.generator_transport_rechart_values p q hpS hqS
    change generatorTransportRechart F (generatorTransportIn p (c s)) = _ at h
    rw [show generatorTransportIn p (c s) = f s from generator_transport_in_out p _ hps] at h
    exact (congrArg (fun q : GeneratorTransportState => q.2) h).symm
  have hAux := hJet.congr_of_eventuallyEq hEv
  change HasDerivAt (fun s => (phaseIn q (c s).1,(generatorTransportIn q (c s)).2))
    (generatorTransportVector g' (generatorTransportIn q (c t))) t
  rw [he]
  have hh := (hg.read q hq).prodMk hAux
  have hEq : (geodesicField g' (phaseIn q (c t).1),D) =
      generatorTransportVector g' (generatorTransportRechart F (f t)) :=
    Prod.ext (congrArg (geodesicField g') hQ) hD'
  exact hEq ▸ hh

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.generator_transportAt_of_true_written