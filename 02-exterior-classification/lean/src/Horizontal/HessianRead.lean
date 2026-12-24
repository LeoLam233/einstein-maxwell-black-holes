import C30RSeatHorizontalFirstJets
import Mathlib.Analysis.Matrix.Normed

namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section

def c30rSpatialProjection : SpaceTimeModel→L[ℝ]SpaceModel :=
  (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap

def c30rReadSpatialDerivative : (SpaceModel→L[ℝ]ℝ)→L[ℝ](Ix3→ℝ) :=
  ContinuousLinearMap.pi (fun i:Ix3=>ContinuousLinearMap.apply ℝ ℝ (endUnitAxis i))

theorem c30rPhysicalHeightHessianJet (w : SpaceModel→ℝ) (z : SpaceTimeModel)
    (dd : DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z)) :
    DifferentiableAt ℝ (c30rHeightSlope w) z ∧
      ∀ h:SpaceTimeModel,fderiv ℝ (c30rHeightSlope w) z h=
        c30rReadSpatialDerivative (fderiv ℝ (fderiv ℝ w) (c30rSpatialProjection z) (c30rSpatialProjection h)) := by
  have d := c30rReadSpatialDerivative.hasFDerivAt.comp z (dd.hasFDerivAt.comp z c30rSpatialProjection.hasFDerivAt)
  change HasFDerivAt (c30rHeightSlope w) _ z at d
  refine ⟨d.differentiableAt,fun h=>?_⟩
  rw [d.fderiv];rfl

theorem c30rGenuineHeightSecondJetsPayAllSpacetimeSlopes (u : ℕ→SpaceModel→ℝ) (w : SpaceModel→ℝ) (x:SpaceModel)
    (d : ∀ᶠ n in atTop,DifferentiableAt ℝ (fderiv ℝ (u n)) x) (wd : DifferentiableAt ℝ (fderiv ℝ w) x)
    (sl : Tendsto (fun n=>fderiv ℝ (u n) x) atTop (𝓝 (fderiv ℝ w x)))
    (hs : Tendsto (fun n=>fderiv ℝ (fderiv ℝ (u n)) x) atTop (𝓝 (fderiv ℝ (fderiv ℝ w) x))) :
    let z:=fun n=>c30rHeightPoint (u n) x
    let y:=c30rHeightPoint w x
    (∀ᶠ n in atTop,DifferentiableAt ℝ (c30rHeightSlope (u n)) (z n)) ∧
      DifferentiableAt ℝ (c30rHeightSlope w) y ∧
      Tendsto (fun n=>c30rHeightSlope (u n) (z n)) atTop (𝓝 (c30rHeightSlope w y)) ∧
      ∀ h:SpaceTimeModel,Tendsto (fun n=>fderiv ℝ (c30rHeightSlope (u n)) (z n) h) atTop
        (𝓝 (fderiv ℝ (c30rHeightSlope w) y h)) := by
  intro z y
  have xy (f:SpaceModel→ℝ) : c30rSpatialProjection (c30rHeightPoint f x)=x := c30rHeightPoint_spatial f x
  have curr (n:ℕ) (hn:DifferentiableAt ℝ (fderiv ℝ (u n)) x) := c30rPhysicalHeightHessianJet (u n) (z n) ((xy (u n)).symm ▸ hn)
  have fin := c30rPhysicalHeightHessianJet w y ((xy w).symm ▸ wd)
  refine ⟨d.mono (fun n h=>(curr n h).1),fin.1,?_,?_⟩
  · have S : ∀ f:SpaceModel→ℝ,c30rHeightSlope f (c30rHeightPoint f x)=c30rReadSpatialDerivative (fderiv ℝ f x) := by
      intro f; funext i; change fderiv ℝ f (c30rSpatialProjection (c30rHeightPoint f x)) (endUnitAxis i)=_
      rw [xy]
      rfl
    change Tendsto (fun n=>c30rHeightSlope (u n) (c30rHeightPoint (u n) x)) atTop (𝓝 (c30rHeightSlope w (c30rHeightPoint w x)))
    simp only [S]
    exact c30rReadSpatialDerivative.continuous.continuousAt.tendsto.comp sl
  · intro h
    rw [fin.2 h,xy w]
    let v:=c30rSpatialProjection h
    have ev : Continuous (fun k:SpaceModel→L[ℝ](SpaceModel→L[ℝ]ℝ)=>k v) := continuous_id.clm_apply continuous_const
    have lim := c30rReadSpatialDerivative.continuous.continuousAt.tendsto.comp (ev.continuousAt.tendsto.comp hs)
    apply lim.congr'
    filter_upwards [d] with n hn
    rw [(curr n hn).2 h,xy (u n)]
    rfl

#print axioms c30rGenuineHeightSecondJetsPayAllSpacetimeSlopes
end
end EMClassification.Tod4
