import C30RTod5TheOriginalUnchangedStationaryRimPullbackPaysItsExactSmoothMetricItsTrueComparisonPressureAndTheAffineRightTime
import C30RTod5EachTrueSaturatedPhysicalEndEntersTheActualGlobalMatchingBookFromItsOwnLocalClockGerms
import C30RTod5TheActualOldEndClockKeepsItsTrueFutureTemporalApertureForEverySlowRadialWallAtEveryRealRetainedEventR2
import C30RTod5TheActualFixedComparisonHeightHasOneContinuousPhysicalAngleR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

set_option maxHeartbeats 0 in
/-- The physical log comparison on the fixed original rim is not
an arbitrary prescribed positive pressure. The relative old clock
on that same cofinal end pays it throughout the open original
buffer, at all affine times. Rebasing the stationary zero section
does not change the actual orbit or its reading of the radial wall. -/
theorem c30rTod5_every_sufficiently_slow_actual_logarithmic_wall_is_a_regular_positive_pressure_clock_in_each_same_retained_original_room
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (T:M→ℝ)(read:∀q:H.actualOutsideOpen,N.product.symm q=(T q.val,H.actualOrbitProjection q))
    (U:Set (C30RBase H))(Uo:IsOpen U)(depth:C30RBase H→ℝ)
    (E:C30RTod5ActualDeepEndClock adm U depth)
    (matched:∀x∈c30rTod5ActualPhysicalSaturation adm U,T x=E.t x):
    ∃c>0,c≤1/2 ∧ ∀(h:ℝ→ℝ),ContDiff ℝ ∞ h→(∀v,|deriv h v|≤c)→
      ∀d:ℝ,let σ:=fun x:M=>E.t x-h (E.ell x)+d
      ContMDiffOn STModel RModel ∞ σ (c30rTod5ActualPhysicalSaturation adm U) ∧
      (∀x∈c30rTod5ActualPhysicalSaturation adm U,∀v:TVec x,FutureCausal H.g H.timeDirection x v→
        0<actualStationaryRealTangent (mfderiv STModel RModel σ x v)) ∧
      ∀p:C30RBase H,
        letI:=H.actualOrbitChartedSpace
        let e:=extChartAt CutModel p
        let V:={z:SpaceTimeModel|c30rInsideSource H p z ∧ e.symm (actualAxisRepack z).2∈U}
        let G:=c30rGSharpFromOriginal N Qe p 1
        let θ:=c30rTod5TrueComparisonClock (h∘depth∘e.symm) d
        IsOpen V ∧ (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) V) ∧ ContDiffOn ℝ ∞ θ V ∧
        EqOn θ (σ∘c30rSourceRoom N p) V ∧
        (∀z∈V,IsUnit (G z).det ∧ (G z).transpose=G z ∧ 0<graphActualClockSquare G θ z) ∧
        ∀z∈V,∀w:SpaceTimeModel,FutureCausal H.g H.timeDirection (c30rSourceRoom N p z)
          (mfderiv STModel STModel (c30rSourceRoom N p) z w)→0<fderiv ℝ θ z w:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  let B:=c30rTod5ActualPhysicalSaturation adm U
  have Bo:IsOpen B:=c30rTod5_actual_saturation_of_an_open_orbit_room_is_open adm Uo
  obtain ⟨c,cp,half,evidence⟩:=
    c30rTod5_the_true_deep_clock_keeps_whole_retained_future_temporality_for_every_slow_original_logarithmic_wall adm U depth E Bo
  refine ⟨c,cp,half,?_⟩
  intro h hs hcap d σ
  let a:=fun r:ℝ=> -(h r)+d
  have ac:ContDiff ℝ ∞ a:=hs.neg.add contDiff_const
  have bound(r:ℝ):|deriv a r|≤c:=by
    have dd:deriv a r= -deriv h r:=(((hs.differentiable (by simp) r).hasDerivAt.neg).add_const d).deriv
    rw [dd,abs_neg]
    exact hcap r
  have idσ:(fun x=>E.t x+a (E.ell x))=σ:=funext fun x=>by dsimp only [a,σ];ring
  have actual:=evidence a ac bound
  dsimp only at actual
  rw [idσ] at actual
  refine ⟨actual.1,actual.2,?_⟩
  intro p e V G θ
  let X:=c30rSourceRoom N p
  let zq:=fun z:SpaceTimeModel=>e.symm (actualAxisRepack z).2
  have bo(z:SpaceTimeModel):X z∈B ↔ zq z∈U:=by
    let q:=N.product ((actualAxisRepack z).1,zq z)
    have qread:H.actualOrbitProjection q=zq z:=N.orbit (actualAxisRepack z).1 (zq z)
    change q.val∈B ↔ zq z∈U
    rw [show q.val∈B ↔ H.actualOrbitProjection q∈U from
      c30rTod5_the_original_physical_end_saturation_is_independent_of_which_original_affine_product_writes_the_same_orbit adm U q,qread]
  let P:={z:SpaceTimeModel|c30rInsideSource H p z ∧ X z∈B}
  have Vp:V=P:=Set.ext (fun z=>and_congr_right' (bo z).symm)
  obtain ⟨Po,sm,ss,test,eval⟩:=
    c30rTod5_the_unchanged_actual_rim_room_supplies_its_real_smooth_metric_and_strict_clock_pressure_on_its_whole_original_open_buffer
      N Qe p B Bo σ actual.1 actual.2
  have eq:EqOn θ (σ∘X) V:=by
    intro z Z
    let q:=N.product ((actualAxisRepack z).1,zq z)
    let o:=adm.product.symm q
    have pr:o.2=zq z:=by
      have f:=adm.orbit o.1 o.2
      rw [Prod.mk.eta,adm.product.apply_symm_apply] at f
      exact f.symm.trans (N.orbit (actualAxisRepack z).1 (zq z))
    have ell:E.ell (X z)=depth (zq z):=by
      change E.ell q.val=depth (zq z)
      have m:=E.readEll q (pr.symm ▸ Z.2)
      exact m.trans (congrArg depth pr)
    have tt:E.t (X z)=axisRead (0:Ix4) z:=
      (matched (X z) ((bo z).mpr Z.2)).symm.trans
        (c30rTod5_the_same_matched_original_product_reads_its_own_true_affine_time_in_each_unchanged_four_dimensional_room N T read p z)
    change axisRead (0:Ix4) z-h (depth (zq z))+d=E.t (X z)-h (E.ell (X z))+d
    rw [tt,ell]
  have Vo:IsOpen V:=Vp.symm ▸ Po
  refine ⟨Vo,?_,?_,eq,?_,?_⟩
  · intro i j
    rw [Vp];exact sm i j
  · exact ((show ContDiffOn ℝ ∞ (σ∘X) P from ss).mono (le_of_eq Vp)).congr eq
  · intro z Z
    have A:=test z ⟨Z.1,(bo z).mpr Z.2⟩
    change IsUnit (G z).det ∧ (G z).transpose=G z ∧ 0<graphActualClockSquare G (σ∘X) z at A
    have e:θ=ᶠ[𝓝 z]σ∘X:=(Vo.eventually_mem Z).mono eq
    refine ⟨A.1,A.2.1,?_⟩
    unfold graphActualClockSquare graphActualClockGradient graphActualClockCovector chartPartial at *
    rw [e.fderiv_eq]
    exact A.2.2
  · intro z Z w wv
    have e:θ=ᶠ[𝓝 z]σ∘X:=(Vo.eventually_mem Z).mono eq
    rw [e.fderiv_eq]
    exact eval z ⟨Z.1,(bo z).mpr Z.2⟩ w wv

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_sufficiently_slow_actual_logarithmic_wall_is_a_regular_positive_pressure_clock_in_each_same_retained_original_room
