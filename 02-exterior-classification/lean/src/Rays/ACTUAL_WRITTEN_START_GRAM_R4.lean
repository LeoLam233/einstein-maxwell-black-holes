import RAY_ACTUAL_BEAM_FOCUSING_R6
import GEODESIC_ACTUAL_CONNECTOR_SCREENS_R3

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
  {R : ℝ} {hR : H.R < R} (E : H.ActualSphereRay x₀ hR)

def writtenStartBeam (p : M) (b : ℝ × SpaceModel) : GeodesicState :=
  ((E.beamTerminal p b).2.1,0)

theorem writtenStartBeam_smooth (hs : H.GoodSphere R) {p : M}
    (hp : H.coverPoint x₀ E.finish ∈ (extChartAt STModel p).source) :
    ContDiffAt ℝ (1+1) (E.writtenStartBeam p) (0,E.final.val) :=
  ((E.beamTerminal_smooth p hs hp).snd.fst.of_le (by simp)).prodMk contDiffAt_const

theorem writtenStartBeam_gram_read (_hs : H.GoodSphere R) {p : M}
    (hp : H.coverPoint x₀ E.finish ∈ (extChartAt STModel p).source) (v w : SpaceModel) :
    let y := H.coverPoint x₀ E.finish
    let J := H.tailSpatial E.time (R • E.final.val)
    let B := H.g y
    beamGram H p (E.writtenStartBeam p) E.final.val v w 0 =
      rayGramDet (B (J (R • v)) (J (R • v))) (B (J (R • v)) (J (R • w)))
        (B (J (R • w)) (J (R • w))) := by
  dsimp only
  have hp' : H.tailSweep (E.time,R • E.final.val) ∈ (extChartAt STModel p).source := by
    rwa [← E.finish_read]
  have hr := hR.trans_eq (H.actualSphereRadius_eq hR E.final).symm
  let W := ((R • ContinuousLinearMap.snd ℝ ℝ SpaceModel) : ℝ × SpaceModel →L[ℝ] SpaceModel)
  have hW : HasFDerivAt (fun b : ℝ × SpaceModel => R • b.2) W (0,E.final.val) :=
    (ContinuousLinearMap.snd ℝ ℝ SpaceModel).hasFDerivAt.const_smul R
  have hY : DifferentiableAt ℝ (E.readMap p) (R • E.final.val) :=
    (E.map_smooth hp).differentiableAt (by decide)
  have hf := (hY.hasFDerivAt.comp ((0:ℝ),E.final.val) hW).prodMk
    (hasFDerivAt_const (0:SpaceTimeModel) ((0:ℝ),E.final.val))
  have hF : HasFDerivAt (E.writtenStartBeam p) _ (0,E.final.val) := hf
  have hread (u : SpaceModel) :
      (fderiv ℝ (E.writtenStartBeam p) (0,E.final.val) (0,u)).1 =
        H.tubeJ p (E.time,R • E.final.val) (R • u) := by
    rw [hF.fderiv]
    change fderiv ℝ (E.readMap p) (R • E.final.val) (R • u) = _
    rw [E.read_deriv hr hp']
  have hm (u v : SpaceModel) :
      H.tubeB p (E.time,R • E.final.val) (H.tubeJ p (E.time,R • E.final.val) u)
        (H.tubeJ p (E.time,R • E.final.val) v) =
          H.g (H.coverPoint x₀ E.finish) (H.tailSpatial E.time (R • E.final.val) u)
            (H.tailSpatial E.time (R • E.final.val) v) := by
    rw [H.tubeJ_eq hr hp',H.tubeJ_eq hr hp']
    let U : SpaceTimeModel := H.tailSpatial E.time (R • E.final.val) u
    let V : SpaceTimeModel := H.tailSpatial E.time (R • E.final.val) v
    exact (H.tube_pair hp' U V).trans (congrArg (fun x => H.g x U V) E.finish_read.symm)
  unfold beamGram
  dsimp only
  rw [hread v,hread w]
  change rayGramDet (H.tubeB p (E.time,R • E.final.val) _ _)
    (H.tubeB p (E.time,R • E.final.val) _ _) (H.tubeB p (E.time,R • E.final.val) _ _) = _
  rw [hm,hm,hm]

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.writtenStartBeam_smooth
#print axioms EMClassification.ClassificationInput.ActualSphereRay.writtenStartBeam_gram_read
