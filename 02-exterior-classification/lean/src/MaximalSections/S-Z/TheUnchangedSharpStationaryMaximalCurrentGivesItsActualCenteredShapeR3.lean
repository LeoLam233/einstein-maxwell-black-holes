import C30RTod5ActualStationaryGraphRecenteringPreservesItsWholeOriginalEquationR2
import C30RLead14WrittenConnectionR2
import C30RLead14MaximalActualWeakR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

/-- A true stationary solution can be recentered at an arbitrary
moving bad-height limit of a sharp family, regardless of whether
the unshifted stationary time is temporal. The finite shape is
computed from the exact unrotated stationary flux of this graph and
then read in the physical centered room. No assumed equation of the
tilted solution is used. -/
theorem c30rTod5_the_same_sharp_stationary_maximal_current_pays_its_real_centered_shape_and_original_signed_lapse
    (G : Cov2) (u : SpaceModel→ℝ) (x : SpaceModel) (h : ℝ)
    (V O : Set SpaceModel) (Vo : IsOpen V) (Oo : IsOpen O)
    (inside : MapsTo (fun y=>x+y) O V)
    (uc : ContDiffOn ℝ ∞ u V)
    (stat : ∀ y∈V,∀ b,G (actualAxisRepack.symm (0,y))=G (actualAxisRepack.symm (b,y)))
    (sym : ∀ y∈V,(G (actualAxisRepack.symm (0,y))).transpose=G (actualAxisRepack.symm (0,y)))
    (law : ∀ y∈V,∑ i : Ix3,chartDirectional (endUnitAxis i)
      (actualGraphVerticalFrozenJetFlux G i.succ∘actualGraphFullJetDisplay u) y=0)
    (price : ∀ y∈V,0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope u)
      (actualGraphTiltedRepackImmersion u y))
    (U : Set SpaceTimeModel) (Uo : IsOpen U) (W : SpaceTimeModel) :
    let G₀ := c30rTod5ActualCenteredStationaryMetric G x
    let w := fun y=>u (x+y)-h
    let j := actualGraphTiltedRepackImmersion w
    let ν := stationaryGraphNormalCoord G₀ (actualGraphVerticalPhysicalSlope w)
    (∀ i k,ContDiffOn ℝ ∞ (fun z=>G₀ z i k) U) →
    (∀ z∈U,(G₀ z).det<0) →
    (∀ z∈U,∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,chartB G₀ z a b=graphMinkowskiPair (J a) (J b)) →
    (∀ z∈U,chartB G₀ z W W<0) →
    MapsTo j O U →
    ContDiffOn ℝ ∞ w O ∧ ∀ y∈O,
      let z := j y
      let q := actualGraphTiltedRepackImmersion u (x+y)
      let n := stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope u) q
      0<stationaryGraphPressure G₀ (actualGraphVerticalPhysicalSlope w) z ∧
      G₀ z=G q ∧ ν z=n ∧
      chartB G₀ z (ν z) (ν z)= -1 ∧
      actualGraphImmersionMaximalGauge G₀ j (ν∘j) y=0 ∧
      -chartB G₀ z (ν z) (eAxis 0)= -chartB G q n (eAxis 0) := by
  intro G₀ w j ν gSmooth det lor time cover
  have wc : ContDiffOn ℝ ∞ w O :=
    (uc.comp (contDiff_const.add contDiff_id).contDiffOn inside).sub contDiffOn_const
  have dw (y : SpaceModel) (Y : y∈V) : DifferentiableAt ℝ u y :=
    (uc.contDiffAt (Vo.mem_nhds Y)).differentiableAt (by simp)
  have gsym (z : SpaceTimeModel) : (G₀ z).transpose=G₀ z :=
    c30rTod5_centered_actual_metric_keeps_symmetry_even_on_unused_total_values G x z
  obtain ⟨cone,conn⟩ :=
    c30rLead14_real_lorentz_coefficients_pay_their_own_geodesic_cone G₀ U Uo gSmooth
      (fun z Z=>(det z Z).ne)
      (fun z i j=>(congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A i j) (gsym z)).symm)
      lor (fun _=>W) continuousOn_const time
  have formula (y : SpaceModel) (Y : y∈O) :=
    c30rTod5_the_centered_finite_graph_carries_exactly_its_original_pressure_and_stationary_maximal_current
      G u x h V Vo stat sym dw law y (inside Y)
  have P (y : SpaceModel) (Y : y∈O) :
      0<stationaryGraphPressure G₀ (actualGraphVerticalPhysicalSlope w) (j y) :=
    (formula y Y).1.symm ▸ price (x+y) (inside Y)
  have J (y : SpaceModel) (Y : y∈O) :
      actualGraphTiltedWrittenJetResidual
        (fun i : Ix3=>actualGraphVerticalFrozenJetFlux G₀ i.succ)
        (actualGraphVerticalOriginalLowerSource G₀) (actualGraphFullJetDisplay w y) (graphCoreHessian w y)=0 := by
    have wS := wc.contDiffAt (Oo.mem_nhds Y)
    have wd : DifferentiableAt ℝ w y := wS.differentiableAt (by simp)
    have dW : DifferentiableAt ℝ (fderiv ℝ w) y :=
      (wS.fderiv_right (m:=1) (by simp)).differentiableAt (by simp)
    obtain ⟨Z,WJ,F,_⟩ :=
      actualGraph_the_actual_tilted_height_pays_its_own_positive_jet_room_and_all_genuine_frozen_flux_derivatives
        G₀ U Uo gSmooth det w y (cover Y) (P y Y)
    have DF (i : Ix3) : DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G₀ i.succ)
        (actualGraphFullJetDisplay w y) :=
      ((F i.succ).contDiffAt (Z.isOpen.mem_nhds WJ)).differentiableAt (by simp)
    rw [actualGraph_true_tilted_jet_residual_reads_original_nonstationary_equation
      (fun i : Ix3=>actualGraphVerticalFrozenJetFlux G₀ i.succ)
      (actualGraphVerticalOriginalLowerSource G₀) w y wd dW DF,
      (formula y Y).2.1,(formula y Y).2.2,sub_self]
  have shape :=
    (actualGraph_the_smooth_original_limit_with_its_own_physical_jet_equation_pays_an_ambient_normal_and_true_maximal_gauge
      G₀ w O U Oo Uo wc gSmooth (fun z _=>gsym z) det conn cover (fun _=>W) cone P J).2
  refine ⟨wc,?_⟩
  intro y Y z q n
  have spatial : (actualAxisRepack z).2=y := by
    simp only [z,j,actualGraphTiltedRepackImmersion,ContinuousLinearEquiv.apply_symm_apply]
  have Gz : G₀ z=G q := by
    have S : (G (actualAxisRepack.symm (0,x+(actualAxisRepack z).2))).transpose=
        G (actualAxisRepack.symm (0,x+(actualAxisRepack z).2)) := by
      rw [spatial]
      exact sym _ (inside Y)
    change c30rTod5ActualCenteredStationaryMetric G x z=G q
    rw [c30rTod5_centered_stationary_metric_exactly_keeps_the_original_matrix_on_its_actual_room G x z S,spatial]
    exact stat _ (inside Y) (u (x+y))
  have shift : HasFDerivAt (fun y : SpaceModel=>x+y) (ContinuousLinearMap.id ℝ SpaceModel) y :=
    (hasFDerivAt_id y).const_add x
  have d : fderiv ℝ w y=fderiv ℝ u (x+y) :=
    (((dw (x+y) (inside Y)).hasFDerivAt.comp y shift).sub_const h).fderiv.trans
      (ContinuousLinearMap.comp_id _)
  have Slope :
      actualGraphVerticalPhysicalSlope w z=actualGraphVerticalPhysicalSlope u q := by
    rw [show z=actualGraphTiltedRepackImmersion w y from rfl,
      show q=actualGraphTiltedRepackImmersion u (x+y) from rfl,
      c30rLead14_true_tilted_written_slope_at_the_graph,
      c30rLead14_true_tilted_written_slope_at_the_graph,d]
  have normal : ν z=n := by
    simp only [ν,n,stationaryGraphNormalCoord,stationaryGraphPressure,Gz,Slope]
  exact ⟨P y Y,Gz,normal,(shape y Y).1,(shape y Y).2.2.2,
    by simp only [chartB_eval,Gz,normal]⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_sharp_stationary_maximal_current_pays_its_real_centered_shape_and_original_signed_lapse
