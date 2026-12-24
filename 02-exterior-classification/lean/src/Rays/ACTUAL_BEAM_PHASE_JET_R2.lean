import RAY_ACTUAL_RETREAT_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable (H : ClassificationInput (M:=M) (S:=S))
variable {p : M} {F : ℝ × SpaceModel → GeodesicState} {b : ℝ × SpaceModel}

def chartPhaseCovCLM (p : M) (z : GeodesicState) : GeodesicState →L[ℝ] SpaceTimeModel :=
  ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel +
    (chartGamma (coordTensor H.g p) z.1 z.2).comp
      (ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel)

def beamPositionCLM (p : M) (F : ℝ × SpaceModel → GeodesicState) (b : ℝ × SpaceModel) :
    SpaceModel →L[ℝ] SpaceTimeModel :=
  (chartBackward p (phaseOut p (F b)).1).comp
    ((ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel).comp
      ((fderiv ℝ F b).comp (ContinuousLinearMap.inr ℝ ℝ SpaceModel)))

def beamCovCLM (p : M) (F : ℝ × SpaceModel → GeodesicState) (b : ℝ × SpaceModel) :
    SpaceModel →L[ℝ] SpaceTimeModel :=
  (chartBackward p (phaseOut p (F b)).1).comp
    ((H.chartPhaseCovCLM p (F b)).comp
      ((fderiv ℝ F b).comp (ContinuousLinearMap.inr ℝ ℝ SpaceModel)))

theorem beamPhaseJet (hf : DifferentiableAt ℝ F b)
    (hp : (F b).1 ∈ (extChartAt STModel p).target)
    {c : ℝ → SpaceModel} {v : SpaceModel} (hc : HasDerivAt c v 0) (he : c 0 = b.2) :
    H.PhaseJet (phaseOut p (F b)) (beamPositionCLM p F b v) (H.beamCovCLM p F b v)
      (fun t => phaseOut p (F (b.1,c t))) := by
  let d := fun s : ℝ => (b.1,c s)
  have hd : HasDerivAt d (0,v) 0 := (hasDerivAt_const _ _).prodMk hc
  have hd₀ : d 0 = b := by
    change (b.1,c 0) = b
    rw [he]
  have hw := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hd₀.symm
  have hp' : (phaseOut p (F b)).1 ∈ (extChartAt STModel p).source :=
    (extChartAt STModel p).map_target hp
  obtain ⟨J,P,h,hwJ,hwP⟩ := phaseJet_out (H:=H) (p:=p) hp'
    ((congrArg F hd₀).trans (phaseIn_out p hp).symm) hw
  have hJ : beamPositionCLM p F b v = J := by
    change chartBackward p (phaseOut p (F b)).1 (fderiv ℝ F b (0,v)).1 = J
    rw [hwJ]
    exact chartBackward_forward p (phaseOut p (F b)).1 hp' J
  have hP : H.beamCovCLM p F b v = P := by
    change chartBackward p (phaseOut p (F b)).1
      (covVariation (coordTensor H.g p) (F b) (fderiv ℝ F b (0,v))) = P
    rw [phaseIn_out p hp] at hwP
    rw [hwP]
    exact chartBackward_forward p (phaseOut p (F b)).1 hp' P
  rw [hJ,hP]
  exact h

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.beamPhaseJet
