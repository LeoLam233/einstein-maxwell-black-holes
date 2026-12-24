import RAY_ACTUAL_BEAM_AT_ZERO_R2
import RAY_ACTUAL_POSITION_RATE
import RAY_ACTUAL_SHORTER_SHOT
import RAY_ACTUAL_WRITTEN_START_GRAM_R4

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section
namespace ActualSphereRay

variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {x : actualPathClassCover x₀} {R : ℝ} {hR : H.R < R}
  {E : H.ActualSphereRay x₀ hR} {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

theorem canonicalPositionGram_zero_read (hs : H.GoodSphere R) {p : M}
    (hp : H.coverPoint x₀ E.finish ∈ (extChartAt STModel p).source)
    {v w : SpaceModel} (hv : inner ℝ E.final.val v = 0) (hw : inner ℝ E.final.val w = 0) :
    canonicalPositionGram H R E.time 0 E.final v w =
      beamGram H p (E.writtenStartBeam p) E.final.val v w 0 := by
  obtain ⟨q,F,hF⟩ := E.zero_position_beam hs
  rw [hF.canonicalGram_eq le_rfl hv hw]
  have hq := (hF.flight.self_of_nhds le_rfl E.final.property).1
  have hG := E.writtenStartBeam_smooth hs hp
  have hlabel := E.beamTerminal_eventually_read p hs hp
  have hc : Tendsto (fun b : SpaceModel => ((0:ℝ),b)) (𝓝 E.final.val) (𝓝 (0,E.final.val)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hGtarget : (E.writtenStartBeam p (0,E.final.val)).1 ∈ (extChartAt STModel p).target := by
    have hr := (hlabel.self_of_nhds E.final.property)
    change (E.beamTerminal p (0,E.final.val)).2.1 ∈ _
    rw [hr.2 0]
    exact (extChartAt STModel p).map_source hr.1
  apply beamGram_position_independent E.final (hF.smooth.differentiableAt (by decide))
    (hG.differentiableAt (by decide)) hq hGtarget _ hv hw
  filter_upwards [hc.eventually hF.flight,hlabel] with b hbf hbr
  intro hb
  obtain ⟨l,hl⟩ := (hbf le_rfl hb).2
  have he := congrArg Prod.fst (hl.left (Flight.refl H (H.sphereState E.time R b)))
  change (phaseOut q (F (0,b))).1 = _ at he
  rw [he]
  change (H.sphereState E.time R b).1 =
    (extChartAt STModel p).symm (E.beamTerminal p (0,b)).2.1
  rw [(hbr hb).2 0]
  exact ((extChartAt STModel p).left_inv (hbr hb).1).symm

theorem Shot.area_monotone (h : E.Shot x s k f) (hs : H.GoodSphere R)
    (hx : H.coverReach x₀ E.start x) {v w : SpaceModel}
    (hv : inner ℝ E.final.val v = 0) (hw : inner ℝ E.final.val w = 0)
    (h₀ : 0 < canonicalPositionGram H R E.time 0 E.final v w) :
    let A := normalizedRayArea (fun t => canonicalPositionGram H R E.time t E.final v w)
    A 0 = 1 ∧ AntitoneOn A (Icc 0 s) ∧ ∀ t ∈ Icc 0 s, 0 ≤ A t ∧ A t ≤ 1 := by
  dsimp only
  have ha := canonicalPositionGram_normalized_antitone hv hw hs
    (E.canonicalPositionGram_continuous_zero hs hv hw) h₀
    (fun t ht => h.shorter_shot hs hx ht.1 ht.2)
  have hstart := normalizedRayArea_start
    (D:=fun t => canonicalPositionGram H R E.time t E.final v w) h₀
  refine ⟨hstart,ha,?_⟩
  intro t ht
  refine ⟨div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_⟩
  rw [← hstart]
  exact ha ⟨le_rfl,h.pos.le⟩ ht ht.1

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.canonicalPositionGram_zero_read
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.area_monotone
