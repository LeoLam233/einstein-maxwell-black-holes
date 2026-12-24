import integration_tod3.StationaryActualTimeChartBasis
import TOD4_ACTUAL_WRITTEN_PULLBACK_R2
import TOD4_ACTUAL_MAXWELL_CLOSED_R3
import TOD4_ACTUAL_DUAL_CHART_R6

/-! True chart transport of stationary tensor slots, and exact
identification of the new time derivative with the original T. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

theorem actual_coordinatePull_chartB
    (f : SpaceTimeModel→SpaceTimeModel) (B : Cov2) (x : SpaceTimeModel)
    (hf : DifferentiableAt ℝ f x) (i j : Ix4) :
    actualCoordinatePull f B x i j=chartB B (f x)
      (fderiv ℝ f x (eAxis i)) (fderiv ℝ f x (eAxis j)) := by
  have J : actualChartJacobian f x=fluxTransferMatrix (fderiv ℝ f x) := by
    ext a b
    rw [actual_axis_jacobian f x hf,fluxTransferMatrix_apply]
  unfold actualCoordinatePull
  rw [J]
  exact fluxTransferMatrix_pair B (f x) (fderiv ℝ f x) i j

theorem actual_stationary_chart_translation_jet
    (f G : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel) (t : ℝ)
    (h₀ : DifferentiableAt ℝ f x) (h₁ : DifferentiableAt ℝ f (x+t • eAxis 0))
    (hG : DifferentiableAt ℝ G (f x))
    (iso : (fun y=>f (y+t • eAxis 0)) =ᶠ[𝓝 x] (fun y=>G (f y))) :
    fderiv ℝ f (x+t • eAxis 0)=(fderiv ℝ G (f x)).comp (fderiv ℝ f x) := by
  have shift : HasFDerivAt (fun y=>y+t • eAxis 0) (ContinuousLinearMap.id ℝ SpaceTimeModel) x :=
    (hasFDerivAt_id x).add_const _
  have L := (h₁.hasFDerivAt.comp x shift).fderiv
  have R := (hG.hasFDerivAt.comp x h₀.hasFDerivAt).fderiv
  exact ((ContinuousLinearMap.comp_id _).symm.trans L.symm).trans ((iso.fderiv_eq).trans R)

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actual_stationary_pull_on_affine_box
    (H : ClassificationInput (M:=M) (S:=S)) (B : MetricField M)
    (hB : StationaryTensor H.flow B) (p : M) (f : SpaceTimeModel→SpaceTimeModel)
    (x : SpaceTimeModel) (t : ℝ)
    (hx : f x∈(extChartAt STModel p).target)
    (ht : H.flow.eval t ((extChartAt STModel p).symm (f x))∈(extChartAt STModel p).source)
    (h₀ : DifferentiableAt ℝ f x) (h₁ : DifferentiableAt ℝ f (x+t • eAxis 0))
    (hG : DifferentiableAt ℝ (fun y=>Tod4.chartWrittenFlow H.flow p (t,y)) (f x))
    (iso : (fun y=>f (y+t • eAxis 0)) =ᶠ[𝓝 x]
      (fun y=>Tod4.chartWrittenFlow H.flow p (t,f y))) (i j : Ix4) :
    actualCoordinatePull f (coordTensor B p) (x+t • eAxis 0) i j=
      actualCoordinatePull f (coordTensor B p) x i j := by
  let G := fun y=>Tod4.chartWrittenFlow H.flow p (t,y)
  have xyz : f (x+t • eAxis 0)=G (f x) := iso.self_of_nhds
  have fD := actual_stationary_chart_translation_jet f G x t h₀ h₁ hG iso
  rw [actual_coordinatePull_chartB f _ _ h₁,actual_coordinatePull_chartB f _ _ h₀,xyz,fD]
  exact Tod4.actualWrittenTensor_pullback H.flow B hB p t (f x)
    (fderiv ℝ f x (eAxis i)) (fderiv ℝ f x (eAxis j)) hx ht

theorem actual_affine_chart_time_is_original
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (hf : DifferentiableAt ℝ f x) (hx : f x∈(extChartAt STModel p).target)
    (read : (fun s : ℝ=>f (x+s • eAxis 0)) =ᶠ[𝓝 0]
      (fun s=>Tod4.chartWrittenFlow H.flow p (s,f x))) :
    fderiv ℝ f x (eAxis 0)=Tod4.writtenGenerator H.flow p (f x) := by
  have A : HasDerivAt (fun s : ℝ=>x+s • eAxis 0) (eAxis 0) 0 := by
    have D := (hasDerivAt_id' (0:ℝ)).smul_const (eAxis 0)
    simpa only [one_smul] using D.const_add x
  have origin : x+(0:ℝ) • eAxis 0=x := by simp
  have ours := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 A origin.symm
  have theirs := Tod4.writtenTime_hasDerivAt_actualT H p (f x) hx
  dsimp only at theirs
  rw [←Tod4.writtenGenerator_eq_actual H p (f x) hx] at theirs
  exact ours.deriv.symm.trans (read.deriv_eq.trans theirs.deriv)

#print axioms actual_coordinatePull_chartB
#print axioms actual_stationary_pull_on_affine_box
#print axioms actual_affine_chart_time_is_original
end
end EMClassification.Tod3.ChartCovariance

