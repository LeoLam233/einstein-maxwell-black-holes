import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_TRANSPORT_NEAR_REST_FLIGHT
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_PHYSICAL_PAIR_SCALAR
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1800000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The original metric pairing of two physically parallel vectors has zero
ordinary scalar derivative, with just one true chart and a germ of base
continuity. No perpendicularity between either vector and the path is used. -/
theorem ClassificationInput.other_end_actual_native_parallel_pair_has_zero_scalar_metric_velocity
    (H:ClassificationInput (M:=M) (S:=S)) (b:ℝ→M) (L E F:ℝ→SpaceTimeModel) (t:ℝ)
    (hb:ContinuousAt b t) (p:M) (hp:b t∈(extChartAt STModel p).source) :
    let e := extChartAt STModel p
    let V := fun (u:ℝ→SpaceTimeModel) s => chartForward p (b s) (u s)
    let G := coordTensor H.g p
    HasDerivAt (e ∘ b) (V L t) t →
    HasDerivAt (V E) (-chartGamma G (e (b t)) (V L t) (V E t)) t →
    HasDerivAt (V F) (-chartGamma G (e (b t)) (V L t) (V F t)) t →
    HasDerivAt (fun s => H.g (b s) (E s) (F s)) 0 t := by
  dsimp only
  intro hx hE hF
  let e := extChartAt STModel p
  let G := coordTensor H.g p
  let V := fun (u:ℝ→SpaceTimeModel) s => chartForward p (b s) (u s)
  have hm := actualMetricConnectionAt H.g H.g_smooth H.lorentz p _ (e.map_source hp)
  have h := hm.pair_deriv hx rfl hE hF
  let A := chartGamma G (e (b t)) (V L t)
  have hh : HasDerivAt (fun s => chartB G (e (b s)) (V E s) (V F s))
      (chartB G (e (b t)) (-(A (V E t))+A (V E t)) (V F t)+
       chartB G (e (b t)) (V E t) (-(A (V F t))+A (V F t))) t := h
  simp only [neg_add_cancel,map_zero,zero_apply,add_zero] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [hb.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hp)] with y hy
  dsimp only [G,e,V]
  rw [chartB_read_at_source _ p (b y) hy,chartBackward_forward p (b y) hy (E y),chartBackward_forward p (b y) hy (F y)]

/-- The true Gamma transport certificate for an arbitrary old generator field
preserves all three physical slots g(V,V), g(V,K), g(K,K) from launch to
arrival. This includes nullity of transported K without assuming it off axis. -/
theorem ClassificationInput.other_end_actual_native_radial_transport_flight_preserves_all_three_physical_Gram_slots
    (H:ClassificationInput (M:=M) (S:=S)) {a d:(M×SpaceTimeModel)×SpaceTimeModel}
    (hf:H.GeneratorTransportFlight a d) :
    H.g d.1.1 d.1.2 d.1.2=H.g a.1.1 a.1.2 a.1.2 ∧
    H.g d.1.1 d.1.2 d.2=H.g a.1.1 a.1.2 a.2 ∧
    H.g d.1.1 d.2 d.2=H.g a.1.1 a.2 a.2 := by
  obtain ⟨c,h₀,h₁,hc⟩ := hf
  subst a
  subst d
  let b := fun t:ℝ => (c t).1.1
  let V := fun t:ℝ => (c t).1.2
  let K := fun t:ℝ => (c t).2
  have hJet (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
      HasDerivAt (fun s => H.g (b s) (V s) (V s)) 0 t ∧
      HasDerivAt (fun s => H.g (b s) (V s) (K s)) 0 t ∧
      HasDerivAt (fun s => H.g (b s) (K s) (K s)) 0 t := by
    let p := b t
    let e := extChartAt STModel p
    let G := coordTensor H.g p
    let Z := fun s:ℝ => e (b s)
    let W := fun s:ℝ => chartForward p (b s) (V s)
    let N := fun s:ℝ => chartForward p (b s) (K s)
    have hp : b t∈e.source := mem_extChartAt_source p
    have hC : ContinuousAt b t := (hc t ht).geo.cont
    have h := (hc t ht).written p hp
    have hz : HasDerivAt Z (W t) t := h.fst.fst
    have hN : HasDerivAt N (-chartGamma G (Z t) (W t) (N t)) t := h.snd
    have hW : HasDerivAt W (-chartGamma G (Z t) (W t) (W t)) t := by
      rw [←chartGamma_geodesic]
      exact h.fst.snd
    exact ⟨H.other_end_actual_native_parallel_pair_has_zero_scalar_metric_velocity b V V V t hC p hp hz hW hW,
      H.other_end_actual_native_parallel_pair_has_zero_scalar_metric_velocity b V V K t hC p hp hz hW hN,
      H.other_end_actual_native_parallel_pair_has_zero_scalar_metric_velocity b V K K t hC p hp hz hN hN⟩
  have hConst (F:ℝ→ℝ) (h:∀ t∈Icc (0:ℝ) 1,HasDerivAt F 0 t) : F 1=F 0 := by
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope F (show (0:ℝ)<1 by norm_num)
      (fun t h' => (h t h').continuousAt.continuousWithinAt)
      (fun t h' => (h t (Ioo_subset_Icc_self h')).differentiableAt.differentiableWithinAt)
    rw [(h _ (Ioo_subset_Icc_self ht)).deriv,sub_zero,div_one] at he
    exact sub_eq_zero.mp he.symm
  have hu := hConst (fun t => H.g (b t) (V t) (V t)) (fun t ht => (hJet t ht).1)
  have hw := hConst (fun t => H.g (b t) (V t) (K t)) (fun t ht => (hJet t ht).2.1)
  have hk := hConst (fun t => H.g (b t) (K t) (K t)) (fun t ht => (hJet t ht).2.2)
  exact ⟨hu,hw,hk⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_parallel_pair_has_zero_scalar_metric_velocity
#print axioms EMClassification.ClassificationInput.other_end_actual_native_radial_transport_flight_preserves_all_three_physical_Gram_slots
