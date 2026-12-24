import C30RTod5TheNativeOuterSwitchKeepsItsUnrotatedTimelikeDirectionUnderTheSameActualSpatialRechart
import C30RTod5TheTrueHarmonicOuterAngleCarriesItsLiteralRoundBilinearMetricAndTheExactlyOrthogonalCartesianRadialLegR4
import C30RTod5TheActualInnerAndOuterSwitchRadiiAreExactlyUnroundedOnBothPagesWithTheirTrueSignedRadialDerivativeR3

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)

def c30rTod5TrueSignedPolarSpatialJacobian (F:SpaceModel→SpaceModel) (x:SpaceModel) : Matrix Ix3 Ix3 ℝ :=
  fun i j => (fderiv ℝ F x (endUnitAxis j)) i

private theorem c30rTod5_flat_time_block_pulled_back_by_the_actual_stationary_spatial_matrix (a:ℝ)(J:Matrix Ix3 Ix3 ℝ):
    let E:=actualFillingStationaryBlock J
    c30rTod5ActualTimeSpatialBlock (-a) (J.transpose*J)=
      E.transpose*c30rTod5ActualTimeSpatialBlock (-a) (1:Matrix Ix3 Ix3 ℝ)*E:=by
  intro E
  let U:Matrix Ix4 Ix4 ℝ:=fun i j=>Fin.cases (Fin.cases (-a) (fun _=>0) j)
        (fun k=>Fin.cases 0 (J.transpose k) j) i
  have h:E.transpose*c30rTod5ActualTimeSpatialBlock (-a) (1:Matrix Ix3 Ix3 ℝ)=U:=by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [U,E,actualFillingStationaryBlock,c30rTod5ActualTimeSpatialBlock,Matrix.mul_apply,
        Fin.sum_univ_succ,Matrix.one_apply]
  rw [h]
  ext i j
  change c30rTod5ActualTimeSpatialBlock (-a) (J.transpose*J) i j=(U*E) i j
  conv_rhs => rw [Matrix.mul_apply]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [U,E,actualFillingStationaryBlock,c30rTod5ActualTimeSpatialBlock,Matrix.mul_apply,Fin.sum_univ_succ]

/-- It is the physical polar derivative of the relevant outer
signed chart, not an auxiliary orthogonal approximation. Both
orientations of the radial variable therefore read the same flat
model in the receiver, at the actual original radius of this point. -/
theorem c30rTod5_the_actual_outer_signed_polar_differential_pulls_back_the_cartesian_flat_model_to_its_exact_round_cap
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(n:Ω→SpaceModel)(β:Ω)(r a g dr:ℝ)
    (rad:ℝ→ℝ)(x:SpaceModel)(xn:DifferentiableAt ℝ n β)
    (rEq:(rad (L.symm x).1,(L.symm x).2)=(r,β))
    (rd:HasDerivAt rad dr (L.symm x).1)(dg:dr^2=1/g^2)
    (γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)
    (polar:∀u v:ℝ×Ω,
      let D:=fderiv ℝ (fun w:ℝ×Ω=>w.1 • n w.2) (r,β)
      inner ℝ (D u) (D v)=u.1*v.1+r^2*γ u.2 v.2):
    let F:=fun x:SpaceModel=>rad (L.symm x).1 • n (L.symm x).2
    let J:=c30rTod5TrueSignedPolarSpatialJacobian F x
    let E:=actualFillingStationaryBlock J
    DifferentiableAt ℝ F x ∧
      c30rTod5ActualSignedTubeMatrix L (a^2) (1/g^2) ((r^2) • γ) 0=
        E.transpose*c30rTod5ActualTimeSpatialBlock (-a^2) (1:Matrix Ix3 Ix3 ℝ)*E:=by
  intro F J E
  let P:(ℝ×Ω)→L[ℝ](ℝ×Ω):=
    (dr • ContinuousLinearMap.fst ℝ ℝ Ω).prod (ContinuousLinearMap.snd ℝ ℝ Ω)
  let f : ℝ×Ω→SpaceModel := fun w=>w.1 • n w.2
  let H : SpaceModel→ℝ×Ω := fun y=>(rad (L.symm y).1,(L.symm y).2)
  have df:DifferentiableAt ℝ f (r,β):=by
    change DifferentiableAt ℝ (fun w:ℝ×Ω=>w.1 • n w.2) (r,β)
    have N:DifferentiableAt ℝ (fun w:ℝ×Ω=>n w.2) (r,β):=
      xn.comp (r,β) (differentiableAt_snd : DifferentiableAt ℝ (Prod.snd:ℝ×Ω→Ω) (r,β))
    exact (differentiableAt_fst : DifferentiableAt ℝ (Prod.fst:ℝ×Ω→ℝ) (r,β)).smul N
  have hh:HasFDerivAt H (P.comp (L.symm:SpaceModel→L[ℝ](ℝ×Ω))) x:=by
    have fa:HasFDerivAt (fun w:ℝ×Ω=>rad w.1) (dr • ContinuousLinearMap.fst ℝ ℝ Ω) (L.symm x):=by
      have K:=rd.hasFDerivAt.comp (L.symm x)
        (hasFDerivAt_fst:HasFDerivAt (Prod.fst:ℝ×Ω→ℝ) (ContinuousLinearMap.fst ℝ ℝ Ω) (L.symm x))
      have D:(ContinuousLinearMap.toSpanSingleton ℝ dr).comp (ContinuousLinearMap.fst ℝ ℝ Ω)=
          dr • ContinuousLinearMap.fst ℝ ℝ Ω:=by
        apply ContinuousLinearMap.ext
        intro w
        change w.1*dr=dr*w.1
        exact mul_comm _ _
      rw [←D]
      exact K
    have pair:HasFDerivAt (fun w:ℝ×Ω=>(rad w.1,w.2)) P (L.symm x):=fa.prodMk hasFDerivAt_snd
    exact pair.comp x L.symm.toContinuousLinearMap.hasFDerivAt
  have dfh:HasFDerivAt F ((fderiv ℝ f (r,β)).comp (P.comp (L.symm:SpaceModel→L[ℝ](ℝ×Ω)))) x:=
    (show HasFDerivAt f (fderiv ℝ f (r,β)) (H x) by rw [show H x=(r,β) from rEq];exact df.hasFDerivAt).comp x hh
  have Jy:(J.transpose*J)=c30rTod5ActualSignedTubeSpatial L (1/g^2) ((r^2) • γ):=by
    ext i j
    let u:=P (L.symm (endUnitAxis j))
    let v:=P (L.symm (endUnitAxis i))
    let D:=fderiv ℝ f (r,β)
    have jr (i j:Ix3):J i j=(D (P (L.symm (endUnitAxis j)))) i:=by
      change (fderiv ℝ F x (endUnitAxis j)) i=_
      rw [dfh.fderiv]
      rfl
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply,jr]
    change (∑ k:Ix3,(D v) k*(D u) k)=_
    have fin:inner ℝ (D u) (D v)=(∑ k:Ix3,(D v) k*(D u) k):=by
      simp [PiLp.inner_apply, RCLike.inner_apply]
    rw [←fin,show inner ℝ (D u) (D v)=u.1*v.1+r^2*γ u.2 v.2 from polar u v]
    change (dr*(L.symm (endUnitAxis j)).1)*(dr*(L.symm (endUnitAxis i)).1)+
      r^2*γ (L.symm (endUnitAxis j)).2 (L.symm (endUnitAxis i)).2=
      (1/g^2)*(L.symm (endUnitAxis j)).1*(L.symm (endUnitAxis i)).1+
      r^2*γ (L.symm (endUnitAxis j)).2 (L.symm (endUnitAxis i)).2
    rw [←dg]
    ring
  refine ⟨dfh.differentiableAt,?_⟩
  have term:(fun i:Ix3=>(L (0,(0:Ω))) i)=(fun _=>0):=by
    funext i
    change (L (0:(ℝ×Ω))) i=0
    rw [map_zero]
    rfl
  have zero:rankTerm (fun _ : Ix4=>(0:ℝ)) actualFillingADMTimeCovector=0:=by
    ext i j
    simp [rankTerm_slot]
  change actualFillingADMShiftMatrix _ (fun i:Ix3=>(L (0,(0:Ω))) i) 1=_
  rw [term]
  have zr:actualFillingADMSpatialShift (fun _ : Ix3=>(0:ℝ))=(fun _ : Ix4=>0):=by
    funext i
    cases i using Fin.cases <;> rfl
  simp only [actualFillingADMShiftMatrix,actualRankMetric,actualRankA,zr,
    one_mul,div_one,zero_smul,zero_mul,one_smul,zero,add_zero,Matrix.transpose_one,
    Matrix.one_mul,Matrix.mul_one]
  rw [←Jy]
  exact c30rTod5_flat_time_block_pulled_back_by_the_actual_stationary_spatial_matrix (a^2) J

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_outer_signed_polar_differential_pulls_back_the_cartesian_flat_model_to_its_exact_round_cap
