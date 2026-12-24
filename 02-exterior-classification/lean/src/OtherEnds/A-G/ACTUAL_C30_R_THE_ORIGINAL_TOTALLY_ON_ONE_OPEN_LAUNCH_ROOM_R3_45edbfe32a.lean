import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_SMOOTH_HEIGHT_IN_THE_ACTUAL_FOUR_DIMENSIONAL_CHART_CUTS_OUT_THE_PHYSICAL_HORIZON_EXACTLY_AND_ITS_OWN_GRADIENT_ANNIHILATES_IT_ON_THE_WHOLE_SHEET_GERM_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_SMALL_EXP_PRESERVES_SAME_SHEET_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_ORIGINAL_AFFINE_SPRAY_SMOOTH_R2
import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT
import TOD6_ACTUAL_SUPPORT_AFFINE_METRIC_JET_R2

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

/-- Exact original box; no lifted curve or affine metric jet is
an extra premise. -/
theorem the_original_totally_geodesic_horizon_sheet_takes_every_small_true_tangent_exponential_in_its_genuine_local_launch_room_into_the_actual_original_closed_horizon
    (D : H.ActualHorizonGraphBox p V) (hD : D.OriginalSmoothPhysicalHorizon) :
    let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b y,y)
    let z := extChartAt STModel p p
    ∃ U : Set SpaceModel, IsOpen U ∧ (0:SpaceModel) ∈ U ∧
      ∀ x ∈ U,
        ∃ W : Set (SpaceModel × SpaceModel), IsOpen W ∧ (x,0) ∈ W ∧
          ∀ q ∈ W,
            H.actualExpBase (phaseOut p
              (horizonActualAffinePhase z D.L (X q.1,fderiv ℝ X q.1 q.2))) ∈ H.HplusClosed := by
  dsimp only
  have face:=(D.the_true_four_dimensional_height_is_a_regular_defining_function_for_the_physical_horizon_and_its_metric_gradient_is_tangent_along_the_full_germ hD).2.2
  obtain ⟨r,hr,hb,hGeo⟩ := hD
  let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b y,y)
  let e := extChartAt STModel p
  let z := e p
  let L := D.L
  let G₀ := coordTensor H.g p
  let G := nullFluxBoxMetric G₀ z L
  let f := fun u : SpaceTimeModel => z+L u
  let O := f ⁻¹' e.target
  have hf : Continuous f := continuous_const.add L.continuous
  have hO : IsOpen O := (isOpen_extChartAt_target p).preimage hf
  have hX : Continuous X := (fluxBoxFrame 1 (by norm_num)).continuous.comp
    (D.lip.continuous.prodMk continuous_id)
  have hX0 : X 0 = 0 := by
    change (fluxBoxFrame 1 (by norm_num)) (D.b 0,0) = 0
    rw [D.center]
    exact map_zero _
  have real:∀ᶠ y:SpaceModel in 𝓝 0,e.symm (z+L (X y))∈H.HplusClosed:=by
    have tend:Tendsto X (𝓝 0) (𝓝 0):=hX0 ▸ hX.tendsto 0
    filter_upwards [tend.eventually face] with y hy
    apply hy.1.mpr
    obtain ⟨h₁,h₂⟩:=nullArea_fluxBoxFrame_one_coords (D.b y) y
    change (X y) 0-D.b (nullAreaGraphProjection (X y))=0
    rw [show (X y) 0=D.b y from h₁,show nullAreaGraphProjection (X y)=y from h₂,sub_self]
  obtain ⟨B,sub,Bo,b0⟩:=_root_.mem_nhds_iff.mp real
  let U := (ball (0:SpaceModel) r ∩ B) ∩ X ⁻¹' O
  have hU : IsOpen U := (isOpen_ball.inter Bo).inter (hO.preimage hX)
  have h0 : (0:SpaceModel) ∈ U := by
    refine ⟨⟨mem_ball_self hr,b0⟩,?_⟩
    change z+L (X 0) ∈ e.target
    rw [hX0,map_zero,add_zero]
    exact e.map_source (mem_extChartAt_source p)
  refine ⟨U,hU,h0,fun x hx => ?_⟩
  have hDet (u) (hu : u ∈ O) : (G u).det < 0 :=
    nullArea_affineMetric_det_negative G₀ z u L (actualWritten_lorentz_det_negative H.g H.lorentz p hu)
  have hGS : ContDiffOn ℝ ∞ (geodesicField G) ((Prod.fst : GeodesicState → SpaceTimeModel) ⁻¹' O) :=
    horizon_written_spray_contDiffOn G hO
      (horizon_actual_affineMetric_smooth_on_written_domain H.g H.g_smooth p z L)
      (fun u hu => (hDet u hu).ne)
  obtain ⟨W,Wo,qW,res⟩:=H.original_small_tangent_exponential_stays_on_own_sheet p z L D.b U hU hx (fun _ hy=>hy.2) (hb.mono fun _ hy=>hy.1.1) (fun y hy=>(hGeo y hy.1.1).2.1) (fun y hy v=>by
    have hDom : (X y,v) ∈ (Prod.fst : GeodesicState → SpaceTimeModel) ⁻¹' O := hy.2
    exact (hGS _ hDom).contDiffAt ((hO.preimage continuous_fst).mem_nhds hDom)) (fun y hy=>by
    have hY : z+L (X y) ∈ e.target := hy.2
    refine ⟨actualMetricJetAt H.g H.g_smooth p _ hY,
      actualWritten_lorentz_det_negative H.g H.lorentz p hY,?_,chartB_symm H.g H.lorentz p _⟩
    exact fun i j => (nullArea_actual_affineMetric_contDiffAt H.g H.g_smooth p z (X y) L hY i j).differentiableAt (by norm_num))
  exact ⟨W,Wo,qW,fun q hq=>by obtain ⟨w,hw,eq⟩:=res q hq;rw [eq];exact sub hw.1.2⟩

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.the_original_totally_geodesic_horizon_sheet_takes_every_small_true_tangent_exponential_in_its_genuine_local_launch_room_into_the_actual_original_closed_horizon
