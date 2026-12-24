import RAY_ACTUAL_BEAM_FOCUSING_R6
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
namespace ActualSphereRay

variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {s : ℝ}
    {F : ℝ × SpaceModel → GeodesicState} {a v w : SpaceModel}

theorem beamGram_continuous
    (hF : ContDiffAt ℝ (1+1) F (s,a))
    (hp : (F (s,a)).1 ∈ (extChartAt STModel p).target) :
    ContinuousAt (beamGram H p F a v w) s := by
  let g : ℝ → ℝ × SpaceModel := fun t => (t,a)
  have hg : ContinuousAt g s := continuousAt_id.prodMk continuousAt_const
  have hX : ContinuousAt (fun t => (F (g t)).1) s := (hF.fst.continuousAt.comp (f:=g) hg)
  have hB : ContinuousAt (fun t => chartB (coordTensor H.g p) (F (g t)).1) s :=
    ((actualChartB_smooth H.g H.g_smooth p).continuousOn.continuousAt
      ((isOpen_extChartAt_target p).mem_nhds hp)).comp (f:=fun t => (F (g t)).1) hX
  have hD : ContinuousAt (fun t => fderiv ℝ F (g t)) s :=
    hF.fderiv_right_succ.continuousAt.comp (f:=g) hg
  have hJ (u : SpaceModel) : ContinuousAt (fun t => (fderiv ℝ F (g t) (0,u)).1) s :=
    (hD.clm_apply continuousAt_const).fst
  have hp' (u v : SpaceModel) : ContinuousAt (fun t => chartB (coordTensor H.g p) (F (g t)).1
      (fderiv ℝ F (g t) (0,u)).1 (fderiv ℝ F (g t) (0,v)).1) s :=
    (hB.clm_apply (hJ u)).clm_apply (hJ v)
  unfold beamGram rayGramDet
  exact ((hp' v v).mul (hp' w w)).sub ((hp' v w).mul (hp' v w))

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.beamGram_continuous
