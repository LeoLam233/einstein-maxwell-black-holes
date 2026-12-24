import NULL_AREA_SPHERE_WRITTEN_JET_R2
import GEODESIC_ACTUAL_CONNECTION_DIFFERENTIAL

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S)) {R : ℝ}

theorem raySphereDensity_continuousAt (hR : H.R < R) (a : ActualEndUnitSphere) (t : ℝ)
    {z : LabelPlane} (hz : z ∈ (extChartAt LabelPlaneModel a).target) :
    ContinuousAt (H.raySphereDensity (R:=R) a t) z := by
  let Q := fun b : LabelPlane => (t,R • writtenSphereLabel a b)
  let p := H.tailSweep (Q z)
  let e := extChartAt STModel p
  let X := H.raySphereWrite (R:=R) p a t
  let U := fun i b => fderiv ℝ X b (labelAxis i)
  let G := fun b => chartB (coordTensor H.g p) (X b)
  let C := fun i j b => G b (U i b) (U j b)
  have hq : ContinuousAt (fun b : LabelPlane => R • writtenSphereLabel a b) z := by
    change ContinuousAt ((fun _ : LabelPlane => R) • writtenSphereLabel a) z
    exact continuousAt_const.smul (writtenSphereLabel_smooth a hz).continuousAt
  have hQ : ContinuousAt Q z := continuousAt_const.prodMk hq
  have hu : H.R < ‖(Q z).2‖ :=
    hR.trans_eq (H.actualSphereRadius_eq hR ((extChartAt LabelPlaneModel a).symm z)).symm
  have hp : H.tailSweep (Q z) ∈ e.source := mem_extChartAt_source p
  have hX : ContDiffAt ℝ (1+1) X z := (H.raySphereWrite_jet hR p a t hz hp).1
  have hSweep : ContinuousAt H.tailSweep (Q z) :=
    (H.tailSweep_smooth (t:=(Q z).1) hu).continuousAt
  have hpoint : ContinuousAt (H.tailSweep ∘ Q) z := hSweep.comp hQ
  have hpos : X z ∈ e.target := e.map_source hp
  have hU (i : Fin 2) : ContinuousAt (U i) z :=
    (show ContDiffAt ℝ (1+1) X z from hX).fderiv_right_succ.continuousAt.clm_apply continuousAt_const
  have hG : ContinuousAt G z := ((actualChartB_smooth H.g H.g_smooth p).continuousOn.continuousAt
    ((isOpen_extChartAt_target p).mem_nhds hpos)).comp hX.continuousAt
  have hC (i j : Fin 2) : ContinuousAt (C i j) z := (hG.clm_apply (hU i)).clm_apply (hU j)
  have hD : ContinuousAt (fun b => Real.sqrt (rayGramDet (C 0 0 b) (C 0 1 b) (C 1 1 b))) z := by
    unfold rayGramDet
    exact Real.continuous_sqrt.continuousAt.comp (((hC 0 0).mul (hC 1 1)).sub ((hC 0 1).mul (hC 0 1)))
  refine hD.congr ?_
  filter_upwards [(isOpen_extChartAt_target a).eventually_mem hz,
    hpoint.eventually ((isOpen_extChartAt_source p).eventually_mem hp)] with b hb hb'
  have hu' : H.R < ‖(Q b).2‖ :=
    hR.trans_eq (H.actualSphereRadius_eq hR ((extChartAt LabelPlaneModel a).symm b)).symm
  have huj := (H.raySphereWrite_jet hR p a t hb hb').2
  have hpair (i j : Fin 2) : C i j b =
      H.g (H.tailSweep (Q b))
        (H.tailSpatial t (Q b).2 (R • fderiv ℝ (writtenSphereLabel a) b (labelAxis i)))
        (H.tailSpatial t (Q b).2 (R • fderiv ℝ (writtenSphereLabel a) b (labelAxis j))) := by
    unfold C G U X
    rw [huj,huj,H.tubeJ_eq hu' hb',H.tubeJ_eq hu' hb']
    exact H.tube_pair hb' _ _
  rw [hpair,hpair,hpair]
  rfl

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.raySphereDensity_continuousAt
