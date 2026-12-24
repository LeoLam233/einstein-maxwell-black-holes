import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_MAXWELL_ZERO_AREA_ROOM_KILLS_CURVATURE_IN_TWO_RADICAL_SLOTS_FOR_THE_ACTUAL_RADIAL_CLOCK_TRANSPORT
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_ZERO_AREA_SHEET_FORCES_THE_RADIAL_PARALLEL_GENERATOR_AND_ITS_JACOBI_CURVATURE_INTO_THE_SAME_TRUE_NULL_LINE_R6
import TOD6_OTHER_END_ACTUAL_THE_NATIVE_FIRST_SCREEN_SOLVES_THE_FULL_PROJECTED_SPRAY_ON_ANY_PRESCRIBED_SUBROOM_WITH_ITS_AFFINE_GEODESIC_AND_ORIGINAL_RADIAL_TRANSPORT
import TOD6_OTHER_END_ACTUAL_A_TRUE_ORIGINAL_SCREEN_FRAME_CLOCK_LAW_PAYS_THE_PHYSICAL_LAUNCH_VARIATION_WITHOUT_SUPPLYING_ANY_JACOBI_DERIVATIVE_R2
open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

def NativeMarkedSpeedRadialClockFamily (D:H.ActualHorizonGraphBox p V) : Prop :=
  let e:=extChartAt STModel p
  let z:=e p
  let G:=nullFluxBoxMetric (coordTensor H.g p) z D.L
  let O:=(fun w:SpaceTimeModel => z+D.L w) ⁻¹' e.target
  let X:=fun y:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b y,y)
  let k:=chartGradient G (horizonActualGraphDefining D.b)
  ∃ U:Set SpaceModel,IsOpen U ∧ (0:SpaceModel)∈U ∧ ∀ x∈U,
    ∃ A:ActualChartIVP G O (X x),∃ W:Set (SpaceModel×SpaceModel),IsOpen W ∧ (x,0)∈W ∧
      ∀ q∈W,let h:GeodesicState:=(X q.1,fderiv ℝ X q.1 q.2)
        h∈A.domain ∧ ∃ c:ℝ→GeodesicState,c 0=h ∧ TrueGeodesicArc G O c (Icc (0:ℝ) 1) ∧
          ∀ μ:ℝ,μ≠0 → ∃ K:ℝ→SpaceTimeModel,K 0=μ • k (c 0).1 ∧ ParallelAlong G c K ∧
            let f:=fun t:ℝ => (horizonActualAffinePhase z D.L (c t),D.L (K t))
            (∀ t∈Icc (0:ℝ) 1,H.generatorActualTransportEnd (generatorTransportOut p (generatorTransportScale t (f 0)))=
                generatorTransportOut p (generatorTransportScale t (f t))) ∧
            K 0≠0 ∧
            (∀ t∈Icc (0:ℝ) 1,(∃ d:ℝ,-chartR G (c t).1 (K t) (c t).2 (c t).2=d • K t) ∧
              ∀ α β:ℝ,chartR G (c t).1 (c t).2 (α • K t) (β • K t)=0) ∧
            ∀ γ E₁ E₂:ℝ→SpaceTimeModel,∀ β₁ β₂:ℝ,∀ d₁ d₂:SpaceTimeModel,∀ κ₁ κ₂:ℝ,
              let l:=fun s:ℝ => (γ s,β₁ • E₁ s+β₂ • E₂ s)
              l 0=h → HasDerivAt γ (K 0) 0 → HasDerivAt E₁ d₁ 0 → HasDerivAt E₂ d₂ 0 →
              d₁+chartGamma G (γ 0) (K 0) (E₁ 0)=κ₁ • K 0 →
              d₂+chartGamma G (γ 0) (K 0) (E₂ 0)=κ₂ • K 0 →
              ∃ a:ℝ,HasDerivAt (fun s:ℝ => e (H.actualExpBase (phaseOut p (horizonActualAffinePhase z D.L (l s)))))
                (a • D.L (K 1)) 0

theorem own_original_zero_area_graph_constructs_the_native_radial_clock_family_with_its_actual_speed_tests
    (D:H.ActualHorizonGraphBox p V)
    (hZero : ∀ φ:M→ℝ,ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ⊆V → H.actualNullAreaDistribution (chronoPast H.g H.timeDirection H.saturatedEnd) φ=0) :
    D.NativeMarkedSpeedRadialClockFamily := by
  have hD := D.original_horizon_physical_rigidity_of_its_own_zero_box hZero
  have hLaw := D.other_end_actual_native_generator_chart_recurrence_and_radial_curvature_in_one_original_zero_area_room hZero
  obtain ⟨r,hr,hRad⟩ := D.other_end_actual_radial_parallel_transport_on_the_same_original_graph_inherits_its_full_curvature_eigenline hLaw
  obtain ⟨r',hr',hS⟩ := hLaw
  obtain ⟨rZ,hrZ,hZ⟩:=D.other_end_actual_original_maxwell_zero_area_room_kills_the_two_radical_curvature_slots hZero
  let e:=extChartAt STModel p
  let z:=e p
  let G:=nullFluxBoxMetric (coordTensor H.g p) z D.L
  let O:=(fun w:SpaceTimeModel => z+D.L w) ⁻¹' e.target
  let X:=fun y:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b y,y)
  let k:=chartGradient G (horizonActualGraphDefining D.b)
  let P:=nullAreaGraphProjection
  let χ:=fun q:SpaceModel×SpaceModel => (X q.1,fderiv ℝ X q.1 q.2)
  obtain ⟨U,hU,hU₀,hUr,hW⟩ := D.other_end_actual_every_small_original_intrinsic_launch_keeps_all_times_and_genuine_transport_in_any_prescribed_graph_subroom hD (min r (min r' rZ)) (lt_min hr (lt_min hr' hrZ))
  refine ⟨U,hU,hU₀,?_⟩
  have h₁ {y} (hy:y∈U) := ball_subset_ball (min_le_left r (min r' rZ)) (hUr hy)
  have h₂ {y} (hy:y∈U) := ball_subset_ball ((min_le_right r (min r' rZ)).trans (min_le_left r' rZ)) (hUr hy)
  have h₃ {y} (hy:y∈U) := ball_subset_ball ((min_le_right r (min r' rZ)).trans (min_le_right r' rZ)) (hUr hy)
  have hOpen : IsOpen O := (isOpen_extChartAt_target p).preimage (continuous_const.add D.L.continuous)
  have hg := horizon_actual_affineMetric_smooth_on_written_domain H.g H.g_smooth p z D.L
  have hdet (w:SpaceTimeModel) (hw:w∈O) : (G w).det≠0 :=
    (nullArea_affineMetric_det_negative _ _ _ _ (actualWritten_lorentz_det_negative H.g H.lorentz p hw)).ne
  have hGS := horizon_written_spray_contDiffOn G hOpen hg hdet
  intro x hx
  obtain ⟨W,hWo,hxW,hA⟩ := hW x hx
  have hOx : X x∈O := by
    obtain ⟨c,h0,hc,_⟩ := hA (x,0) hxW
    have hw := (hc 0 ⟨le_rfl,zero_le_one⟩).1
    rwa [h0] at hw
  obtain ⟨A,_⟩ := actualChartIVP_smooth_for_original_affine_metric G O hOpen (X x) hOx hGS
  have hXX : ContDiffAt ℝ (1+1) X x := (hS x (h₂ hx)).1
  let π:SpaceModel×SpaceModel→SpaceModel:=Prod.fst
  have hπ : ContinuousAt π (x,0) := continuous_fst.continuousAt
  have hF : ContinuousAt (fun s:SpaceModel×SpaceModel => X s.1) (x,0) :=
    by
    change ContinuousAt (X ∘ π) (x,0)
    exact ContinuousAt.comp (g:=X) (f:=π) hXX.continuousAt hπ
  have hDF : ContinuousAt (fun s:SpaceModel×SpaceModel => fderiv ℝ X s.1) (x,0) :=
    by
    change ContinuousAt ((fderiv ℝ X) ∘ π) (x,0)
    exact ContinuousAt.comp (g:=fderiv ℝ X) (f:=π) hXX.fderiv_right_succ.continuousAt hπ
  have hMap : ContinuousAt χ (x,0) := hF.prodMk (hDF.clm_apply continuous_snd.continuousAt)
  have hχ0 : χ (x,0)∈A.domain := by
    change (X x,(fderiv ℝ X x) 0)∈A.domain
    rw [map_zero]
    exact A.domain_mem
  obtain ⟨B,hBD,hBo,hxB⟩ := _root_.mem_nhds_iff.mp (hMap.preimage_mem_nhds (A.domain_open.mem_nhds hχ0))
  refine ⟨A,W∩B,hWo.inter hBo,⟨hxW,hxB⟩,?_⟩
  intro q hq
  obtain ⟨c,hc0,hc,hgC,hK⟩ := hA q hq.1
  refine ⟨hBD hq.2,c,hc0,hc,?_⟩
  intro μ hμ
  obtain ⟨K,hK0,hPT,hPhys⟩ := hK (μ • k (c 0).1)
  refine ⟨K,hK0,hPT,hPhys.2.1,?_⟩
  have hR := hRad c K hc hPT (fun t ht => ⟨h₁ (hgC t ht).1,(hgC t ht).2⟩) ⟨μ,hK0⟩
  have hVel := other_end_actual_a_closed_graph_arc_pays_the_true_endpoint_velocities P X c
    (fun t ht => hc.position_jet ht)
    (fun t ht => (hS _ (h₂ (hgC t ht).1)).1.differentiableAt (by norm_num)) (fun t ht => (hgC t ht).2)
  have hTan (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : chartB G (c t).1 (k (c t).1) (c t).2=0 := by
    have hTest := (hS _ (h₂ (hgC t ht).1)).2.2.2.2.2.2.1 (c t).2
    rw [(hgC t ht).2]
    exact hTest.mpr ⟨P (c t).2,hVel t ht⟩
  have hKn : K 0≠0 := by
    rw [hK0]
    apply smul_ne_zero hμ
    intro hk
    have ht : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    have h := (hS _ (h₂ (hgC 0 ht).1)).2.2.2.2.1
    change chartB G (X (P (c 0).1)) (k (X (P (c 0).1))) (eAxis 0)=1 at h
    have hRec : X (P (c 0).1)=(c 0).1 := (hgC 0 ht).2.symm
    rw [hRec,hk,map_zero,zero_apply] at h
    exact zero_ne_one h
  have hEig (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
      ∃ d:ℝ,-chartR G (c t).1 (K t) (c t).2 (c t).2=d • K t := by
    obtain ⟨v,_,hv⟩ := (hR t ht).2.2 (c t).2 (hTan t ht)
    exact ⟨v,hv⟩
  have hTwice (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (α β:ℝ) :
      chartR G (c t).1 (c t).2 (α • K t) (β • K t)=0 := by
    obtain ⟨d,hd⟩:=(hR t ht).1
    have hv := hTan t ht
    have hWeak : chartR G (c t).1 (c t).2 ((α*d) • k (c t).1) ((β*d) • k (c t).1)=0 := by
      rw [(hgC t ht).2] at hv ⊢
      exact hZ _ (h₃ (hgC t ht).1) (c t).2 hv _ _
    rw [hd,smul_smul,smul_smul]
    exact hWeak
  refine ⟨hKn,fun t ht => ⟨hEig t ht,hTwice t ht⟩,?_⟩
  intro γ E₁ E₂ β₁ β₂ d₁ d₂ κ₁ κ₂
  dsimp only
  intro hEq hγ hE₁ hE₂ h₁ h₂'
  exact H.other_end_actual_true_frame_clock_gives_physical_exp_derivative_from_its_original_screen_ODE
    p z (X x) D.L A γ E₁ E₂ β₁ β₂ d₁ d₂ κ₁ κ₂ c K (hc0.trans hEq.symm) ((congrArg (fun u:GeodesicState => u∈A.domain) hEq).mpr (hBD hq.2))
    hc hPT hKn hEig hγ hE₁ hE₂ h₁ h₂'

end ClassificationInput.ActualHorizonGraphBox

theorem ClassificationInput.other_end_actual_visible_horizon_radial_clock_uses_both_true_curvature_readings_of_its_own_speed
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (hp:p∈H.HplusClosed)
    (hI:p∈chronoFuture H.g H.timeDirection H.saturatedEnd) :
    ∃ V:Set M,IsOpen V ∧ p∈V ∧ ∃ D:H.ActualHorizonGraphBox p V,D.NativeMarkedSpeedRadialClockFamily := by
  obtain ⟨V,hV,hpV,⟨D⟩,hZero⟩ := H.original_future_horizon_box_and_zero hp hI
  exact ⟨V,hV,hpV,D,D.own_original_zero_area_graph_constructs_the_native_radial_clock_family_with_its_actual_speed_tests hZero⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.own_original_zero_area_graph_constructs_the_native_radial_clock_family_with_its_actual_speed_tests
#print axioms EMClassification.ClassificationInput.other_end_actual_visible_horizon_radial_clock_uses_both_true_curvature_readings_of_its_own_speed
