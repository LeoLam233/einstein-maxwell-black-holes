import TOD6_ACTUAL_HORIZON_BOX_FRONTIER_GRAPH_R3
import CHRONOLOGY_ACTUAL_POINT_OPEN_COMBINED_R2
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
theorem other_end_actual_first_tangent_launch_in_one_visible_room_stays_on_the_original_ordinary_horizon
    (D : H.ActualHorizonGraphBox p V) (hD : D.OriginalSmoothPhysicalHorizon)
    (hI : p∈chronoFuture H.g H.timeDirection H.saturatedEnd) :
    let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b y,y)
    let z := extChartAt STModel p p
    ∃ U : Set SpaceModel, IsOpen U ∧ (0:SpaceModel) ∈ U ∧
      (∀ x∈U, let q := (extChartAt STModel p).symm (z+D.L (X x))
        q∈H.HplusClosed ∧ q∈chronoFuture H.g H.timeDirection H.saturatedEnd) ∧
      ∀ x ∈ U,
        ∃ W : Set (SpaceModel × SpaceModel), IsOpen W ∧ (x,0) ∈ W ∧
          ∀ q ∈ W, ∃ y ∈ U,
            H.actualExpBase (phaseOut p
              (horizonActualAffinePhase z D.L (X q.1,fderiv ℝ X q.1 q.2))) =
              (extChartAt STModel p).symm (z+D.L (X y)) := by
  dsimp only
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
  obtain ⟨a,ha,hap⟩ := hI
  let vis := {q:M | Chronological H.g H.timeDirection a q}
  have hVis : IsOpen vis := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction a
  let F := fun y:SpaceModel => z+L (X y)
  have hF : Continuous F := continuous_const.add (L.continuous.comp hX)
  have hF0 : F 0=z := by simp only [F,hX0,map_zero,add_zero]
  have hp : p∈e.source := mem_extChartAt_source p
  have hSrc := e.map_source hp
  have hΦ : ContinuousAt (fun y:SpaceModel => e.symm (F y)) 0 := ((continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds hSrc)).comp_of_eq
    (hF.continuousAt (x:=0)) hF0
  have hw0 : e.symm (F 0)=p := by rw [hF0]; exact e.left_inv hp
  have hVis0 : e.symm (F 0)∈vis := by rw [hw0]; exact hap
  have hNV : (fun y => e.symm (F y)) ⁻¹' vis ∈ 𝓝 (0:SpaceModel) := hΦ.preimage_mem_nhds (hVis.mem_nhds hVis0)
  obtain ⟨Wvis,hWV,hOW,hW0⟩ := _root_.mem_nhds_iff.mp hNV
  let U₀ := ball (0:SpaceModel) r ∩ X ⁻¹' O
  let U := U₀∩(X ⁻¹' ball (0:SpaceTimeModel) D.R ∩ Wvis)
  have hU : IsOpen U := (isOpen_ball.inter (hO.preimage hX)).inter ((isOpen_ball.preimage hX).inter hOW)
  have h0 : (0:SpaceModel)∈U := by
    refine ⟨⟨mem_ball_self hr,?_⟩,?_,hW0⟩
    · change z+L (X 0)∈e.target
      rw [hX0,map_zero,add_zero]
      exact hSrc
    · change X 0∈ball (0:SpaceTimeModel) D.R
      rw [hX0]
      exact mem_ball_self D.radius_pos
  refine ⟨U,hU,h0,?_,fun x hx => ?_⟩
  · intro x hx
    have hpos := D.actual_box_horizon_frontier_exact_graph (D.b x,x) hx.2.1
    exact ⟨hpos.mpr rfl,a,ha,hWV hx.2.2⟩
  have hDet (u) (hu : u ∈ O) : (G u).det < 0 :=
    nullArea_affineMetric_det_negative G₀ z u L (actualWritten_lorentz_det_negative H.g H.lorentz p hu)
  have hGS : ContDiffOn ℝ ∞ (geodesicField G) ((Prod.fst : GeodesicState → SpaceTimeModel) ⁻¹' O) :=
    horizon_written_spray_contDiffOn G hO
      (horizon_actual_affineMetric_smooth_on_written_domain H.g H.g_smooth p z L)
      (fun u hu => (hDet u hu).ne)
  apply H.original_small_tangent_exponential_stays_on_own_sheet p z L D.b U hU hx
  · exact fun _ hy => hy.1.2
  · exact hb.mono (fun _ hy => hy.1.1)
  · exact fun y hy => (hGeo y hy.1.1).2.1
  · intro y hy v
    have hDom : (X y,v) ∈ (Prod.fst : GeodesicState → SpaceTimeModel) ⁻¹' O := hy.1.2
    exact (hGS _ hDom).contDiffAt ((hO.preimage continuous_fst).mem_nhds hDom)
  intro y hy
  have hY : z+L (X y) ∈ e.target := hy.1.2
  refine ⟨actualMetricJetAt H.g H.g_smooth p _ hY,
    actualWritten_lorentz_det_negative H.g H.lorentz p hY,?_,chartB_symm H.g H.lorentz p _⟩
  exact fun i j => (nullArea_actual_affineMetric_contDiffAt H.g H.g_smooth p z (X y) L hY i j).differentiableAt
    (by norm_num)

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.other_end_actual_first_tangent_launch_in_one_visible_room_stays_on_the_original_ordinary_horizon
