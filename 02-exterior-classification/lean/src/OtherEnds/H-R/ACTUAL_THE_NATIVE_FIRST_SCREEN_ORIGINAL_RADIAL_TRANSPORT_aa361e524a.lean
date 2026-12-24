import TOD6_OTHER_END_ACTUAL_THE_FIRST_ACTUAL_TANGENT_SCREEN_EXPONENTIAL_STAYS_ON_THE_VISIBLE_PHYSICAL_HORIZON_AND_INSIDE_THE_ORIGINAL_GRAPH_BUFFERS_R2
import TOD6_OTHER_END_ACTUAL_ONE_ORIGINAL_AFFINE_SCREEN_GEODESIC_AND_ITS_PARALLEL_FIELD_READ_THE_CANONICAL_PHYSICAL_TRANSPORT_AT_EVERY_RADIAL_TIME
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

set_option maxHeartbeats 1800000
/-- Keeping the intrinsic solution instead of throwing away everything
but its endpoint gives a physical native flight and its transported
phase at every radius. The graph may be shrunk in advance, for example
to the very neighborhood paying the curvature and recurrence identity. -/
theorem other_end_actual_every_small_original_intrinsic_launch_keeps_all_times_and_genuine_transport_in_any_prescribed_graph_subroom
    (D:H.ActualHorizonGraphBox p V) (hD:D.OriginalSmoothPhysicalHorizon) (ρ:ℝ) (hρ:0<ρ) :
    let z:=extChartAt STModel p p
    let e:=extChartAt STModel p
    let X:=fun y:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b y,y)
    let G:=nullFluxBoxMetric (coordTensor H.g p) z D.L
    let O:=(fun w:SpaceTimeModel => z+D.L w) ⁻¹' e.target
    ∃ U:Set SpaceModel, IsOpen U ∧ (0:SpaceModel)∈U ∧ U⊆ball 0 ρ ∧
      ∀ x∈U,∃ W:Set (SpaceModel×SpaceModel),IsOpen W ∧ (x,0)∈W ∧
        ∀ q∈W,∃ c:ℝ→GeodesicState,
          c 0=(X q.1,fderiv ℝ X q.1 q.2) ∧ TrueGeodesicArc G O c (Icc (0:ℝ) 1) ∧
          (∀ t∈Icc (0:ℝ) 1, nullAreaGraphProjection (c t).1∈U ∧
            (c t).1=X (nullAreaGraphProjection (c t).1)) ∧
          ∀ K₀:SpaceTimeModel,∃ K:ℝ→SpaceTimeModel,K 0=K₀ ∧ ParallelAlong G c K ∧
            let f:=fun t:ℝ => (horizonActualAffinePhase z D.L (c t),D.L (K t))
            (∀ t∈Icc (0:ℝ) 1,H.GeneratorTransportAt (generatorTransportOut p ∘ f) t) ∧
            (∀ t∈Icc (0:ℝ) 1,
              H.generatorActualTransportEnd (generatorTransportOut p (generatorTransportScale t (f 0))) =
                generatorTransportOut p (generatorTransportScale t (f t))) ∧
            H.actualExpPhase (generatorTransportOut p (f 0)).1=(generatorTransportOut p (f 1)).1 := by
  dsimp only
  obtain ⟨r,hr,hb,hGeo⟩ := hD
  let e := extChartAt STModel p
  let z := e p
  let X := fun y:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b y,y)
  let G := nullFluxBoxMetric (coordTensor H.g p) z D.L
  let O := (fun w:SpaceTimeModel => z+D.L w) ⁻¹' e.target
  let U := ball (0:SpaceModel) (min r ρ) ∩ X ⁻¹' O
  have hX : Continuous X := (fluxBoxFrame 1 (by norm_num)).continuous.comp (D.lip.continuous.prodMk continuous_id)
  have hX₀ : X 0=0 := by change (fluxBoxFrame 1 (by norm_num)) (D.b 0,0)=_;rw [D.center];exact map_zero _
  have hO : IsOpen O := (isOpen_extChartAt_target p).preimage (continuous_const.add D.L.continuous)
  have hU : IsOpen U := isOpen_ball.inter (hO.preimage hX)
  have hU₀ : (0:SpaceModel)∈U := by
    refine ⟨mem_ball_self (lt_min hr hρ),?_⟩
    change z+D.L (X 0)∈e.target
    rw [hX₀,map_zero,add_zero]
    exact mem_extChartAt_target p
  have hrU (y:SpaceModel) (hy:y∈U) : y∈ball 0 r := ball_subset_ball (min_le_left _ _) hy.1
  refine ⟨U,hU,hU₀,(fun _ hy => ball_subset_ball (min_le_right _ _) hy.1),?_⟩
  have hDet (w:SpaceTimeModel) (hw:w∈O) : (G w).det ≠ 0 :=
    (nullArea_affineMetric_det_negative _ _ _ _ (actualWritten_lorentz_det_negative H.g H.lorentz p hw)).ne
  have hGS := horizon_written_spray_contDiffOn G hO
    (horizon_actual_affineMetric_smooth_on_written_domain H.g H.g_smooth p z D.L) hDet
  have hB (y:SpaceModel) (hy:y∈U) : ContDiffAt ℝ ∞ D.b y :=
    (hb y (hrU y hy)).contDiffAt (isOpen_ball.mem_nhds (hrU y hy))
  have hV (q:SpaceModel×SpaceModel) (hq:q.1∈U) :
      ContDiffAt ℝ ∞ (horizonActualProjectedGraphSpray G D.b) q := by
    apply horizon_actual_projected_graph_spray_smooth_at G D.b q (hB _ hq)
    have hω : (X q.1,fderiv ℝ X q.1 q.2)∈(Prod.fst : GeodesicState→SpaceTimeModel) ⁻¹' O := hq.2
    exact (hGS _ hω).contDiffAt ((hO.preimage continuous_fst).mem_nhds hω)
  intro x hx
  obtain ⟨W,hW,hxW,hA⟩ := horizon_original_intrinsic_spray_small_unit_arc G D.b U hU hx hV
  refine ⟨W,hW,hxW,?_⟩
  intro q hq
  obtain ⟨a,h₀,hA⟩ := hA q hq
  let c := fun t:ℝ => (X (a t).1,fderiv ℝ X (a t).1 (a t).2)
  have h0 : c 0=(X q.1,fderiv ℝ X q.1 q.2) := by dsimp only [c];rw [h₀]
  have hT (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : fderiv ℝ (horizonActualGraphDefining D.b) (X (a t).1)
      (immersionSecond G X (a t).1 (a t).2 (a t).2)=0 :=
    (horizon_written_graph_tangent_iff_defining_kernel D.b ((hB _ (hA t ht).1).differentiableAt (by simp)) _).mp
      ((hGeo _ (hrU _ (hA t ht).1)).2.1 _ _)
  have hc : TrueGeodesicArc G O c (Icc (0:ℝ) 1) :=
    horizon_actual_graph_intrinsic_arc_lifts G O D.b a (fun t ht => (hA t ht).1.2)
      (fun t ht => (hB _ (hA t ht).1).of_le (by simp)) hT (fun t ht => (hA t ht).2)
  refine ⟨c,h0,hc,?_,?_⟩
  · intro t ht
    have hProj : nullAreaGraphProjection (c t).1=(a t).1 :=
      (nullArea_fluxBoxFrame_one_coords (D.b (a t).1) (a t).1).2
    rw [hProj]
    exact ⟨(hA t ht).1,rfl⟩
  · intro K₀
    have hΓ : ContinuousOn (chartGamma G) O := fun w hw =>
      (H.actual_horizon_affine_connection_and_jet p z D.L hw).1.Γ.continuousAt.continuousWithinAt
    obtain ⟨K,hK₀,hK⟩ := hc.parallel_exists hΓ K₀
    exact ⟨K,hK₀,hK,H.other_end_actual_affine_radial_parallel_arc_reads_the_original_physical_transport_at_every_time
      p z D.L c K hc hK⟩

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.other_end_actual_every_small_original_intrinsic_launch_keeps_all_times_and_genuine_transport_in_any_prescribed_graph_subroom
