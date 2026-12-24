import TOD6_HORIZON_GENERATOR_ACTUAL_AFFINE_PHASE_TRUE_GEODESIC_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_TRANSPORT_INTERMEDIATE_CANONICAL
import TOD6_ACTUAL_HORIZON_AFFINE_RICCI_MAXWELL
import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- An affine normalization of one actual horizon graph changes neither
the real radial geodesic nor its parallel vector. All intermediate
scaled physical endpoints, including both endpoints, use the same K. -/
theorem ClassificationInput.other_end_actual_all_scaled_radial_positions_and_original_parallel_vectors_have_exact_affine_chart_readback
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (z:SpaceTimeModel)
    (L:SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (c:ℝ→GeodesicState) (K:ℝ→SpaceTimeModel) :
    let G₀ := coordTensor H.g p
    let G := nullFluxBoxMetric G₀ z L
    let O := (fun y:SpaceTimeModel => z+L y) ⁻¹' (extChartAt STModel p).target
    let f := fun t:ℝ => (horizonActualAffinePhase z L (c t),L (K t))
    TrueGeodesicArc G O c (Icc (0:ℝ) 1) → ParallelAlong G c K →
    ∀ r∈Icc (0:ℝ) 1,
      let x:=generatorTransportOut p (generatorTransportScale r (f 0))
      let y:=generatorTransportOut p (generatorTransportScale r (f r))
      H.GeneratorTransportFlight x y ∧ H.actualExpPhase x.1=y.1 ∧
        H.generatorActualTransportEnd x=y ∧
        L.symm ((extChartAt STModel p) (H.actualExpBase x.1)-z)=(c r).1 ∧
        L.symm (chartForward p (H.actualExpBase x.1) (H.generatorActualTransportEnd x).2)=K r := by
  dsimp only
  intro hc hK
  let e := extChartAt STModel p
  let G₀ := coordTensor H.g p
  let G := nullFluxBoxMetric G₀ z L
  let f := fun t:ℝ => (horizonActualAffinePhase z L (c t),L (K t))
  have hSym := coordTensor_symm H.g H.lorentz p
  have hData (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
      MetricJetAt G₀ (z+L (c t).1) ∧ (G₀ (z+L (c t).1)).det<0 ∧ MetricJetAt G (c t).1 ∧
        ∀ u v,chartB G₀ (z+L (c t).1) u v=chartB G₀ (z+L (c t).1) v u := by
    have hw : z+L (c t).1∈e.target := (hc t ht).1
    exact ⟨actualMetricJetAt H.g H.g_smooth p _ hw,actualWritten_lorentz_det_negative H.g H.lorentz p hw,
      (H.actual_horizon_affine_connection_and_jet p z L hw).2,chartB_symm H.g H.lorentz p _⟩
  have hf := horizon_actual_affine_phase_true_geodesic G₀ z L e.target (Icc (0:ℝ) 1) c hSym hc hData
  have hJ (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
      (f t).1.1∈e.target ∧ HasDerivAt f (generatorTransportVector G₀ (f t)) t := by
    obtain ⟨hm,hd,hm',hB⟩ := hData t ht
    have hΓ := horizon_affine_metric_connection_slots G₀ z (c t).1 L hSym hB hm hd hm' (c t).2 (K t)
    have hV : HasDerivAt K (-chartGamma G (c t).1 (c t).2 (K t)) t := by
      simpa only [CovDerivAt,zero_sub] using hK t ht
    have hU := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hV
    change HasDerivAt (fun s:ℝ => L (K s)) (L (-(chartGamma G (c t).1 (c t).2 (K t)))) t at hU
    rw [map_neg,hΓ] at hU
    exact ⟨(hf t ht).1,(hf t ht).2.prodMk hU⟩
  intro r hr
  let d := fun t:ℝ => generatorTransportScale r (f (r*t))
  let x:=generatorTransportOut p (generatorTransportScale r (f 0))
  let y:=generatorTransportOut p (generatorTransportScale r (f r))
  have hFly : H.GeneratorTransportFlight x y := by
    refine ⟨generatorTransportOut p ∘ d,?_,?_,?_⟩
    · change generatorTransportOut p (generatorTransportScale r (f (r*0)))=x
      rw [mul_zero]
    · change generatorTransportOut p (generatorTransportScale r (f (r*1)))=y
      rw [mul_one]
    · intro t ht
      have hT : r*t∈Icc (0:ℝ) 1 := ⟨mul_nonneg hr.1 ht.1,
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hr.1 : r*t≤r).trans hr.2⟩
      have hSrc : (d t).1.1∈e.target := (hJ (r*t) hT).1
      exact H.generator_transportAt_of_true_written p hSrc
        (generator_transport_rescaled_arc_at _ f r t (hJ (r*t) hT).2)
  have hEnd : H.generatorActualTransportEnd x=y := H.generatorActualTransportEnd_eq hFly
  have hEP : H.actualExpPhase x.1=y.1 :=
    (H.generatorActualTransportEnd_preserves_actual_geodesic_phase ⟨_,hFly⟩).symm.trans
      (congrArg Prod.fst hEnd)
  have hPt : H.actualExpBase x.1=y.1.1 := congrArg Prod.fst hEP
  have hRad : z+L (c r).1∈e.target := (hc r hr).1
  have hKread : chartForward p y.1.1 y.2=L (K r) :=
    congrArg (fun q:GeneratorTransportState => q.2)
      (generator_transport_in_out p (generatorTransportScale r (f r)) hRad)
  refine ⟨hFly,hEP,hEnd,?_,?_⟩
  · rw [hPt]
    change L.symm (e (e.symm (z+L (c r).1))-z)=(c r).1
    rw [e.right_inv hRad,add_sub_cancel_left,L.symm_apply_apply]
  · rw [hPt,hEnd,hKread,L.symm_apply_apply]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_all_scaled_radial_positions_and_original_parallel_vectors_have_exact_affine_chart_readback
