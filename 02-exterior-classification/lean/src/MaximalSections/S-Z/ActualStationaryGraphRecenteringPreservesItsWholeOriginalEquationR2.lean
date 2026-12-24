import C30RLead14RealADMResidualReconstructionR2
import C30RLead14OriginalStrictPressurePriceR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The original tensor in the same native room with a new spatial
origin. Reading it at clock zero is exact on the whole stationary
fiber. A symmetric default only affects points outside the true
metric chart, whose original entries are not used. -/
def c30rTod5ActualCenteredStationaryMetric (G : Cov2) (x : SpaceModel) : Cov2 := by
  classical
  exact fun z=>
    let a := G (actualAxisRepack.symm (0,x+(actualAxisRepack z).2))
    if a.transpose=a then a else 0

theorem c30rTod5_centered_actual_metric_keeps_symmetry_even_on_unused_total_values
    (G : Cov2) (x : SpaceModel) (z : SpaceTimeModel) :
    (c30rTod5ActualCenteredStationaryMetric G x z).transpose=c30rTod5ActualCenteredStationaryMetric G x z := by
  classical
  unfold c30rTod5ActualCenteredStationaryMetric
  dsimp only
  split
  · assumption
  · exact Matrix.transpose_zero

theorem c30rTod5_centered_stationary_metric_exactly_keeps_the_original_matrix_on_its_actual_room
    (G : Cov2) (x : SpaceModel) (z : SpaceTimeModel)
    (S : (G (actualAxisRepack.symm (0,x+(actualAxisRepack z).2))).transpose=
      G (actualAxisRepack.symm (0,x+(actualAxisRepack z).2))) :
    c30rTod5ActualCenteredStationaryMetric G x z=
      G (actualAxisRepack.symm (0,x+(actualAxisRepack z).2)) := by
  classical
  simp only [c30rTod5ActualCenteredStationaryMetric,if_pos S]

theorem c30rTod5_true_stationary_recenter_keeps_every_frozen_flux_on_the_same_physical_spatial_label
    (G : Cov2) (x y p : SpaceModel) (i : Ix4) (a b : ℝ)
    (S : (G (actualAxisRepack.symm (0,x+y))).transpose=G (actualAxisRepack.symm (0,x+y)))
    (Stat : G (actualAxisRepack.symm (0,x+y))=G (actualAxisRepack.symm (b,x+y))) :
    actualGraphVerticalFrozenJetFlux (c30rTod5ActualCenteredStationaryMetric G x) i (y,a,p)=
      actualGraphVerticalFrozenJetFlux G i (x+y,b,p) := by
  classical
  have T : (G (actualAxisRepack.symm (b,x+y))).transpose=G (actualAxisRepack.symm (b,x+y)) := by
    rw [←Stat]
    exact S
  simp only [actualGraphVerticalFrozenJetFlux,actualGraphVerticalPhysicalFlux,
    chartVolumeDensity,stationaryGraphNormalCoord,stationaryGraphPressure,c30rTod5ActualCenteredStationaryMetric,
    ContinuousLinearEquiv.apply_symm_apply,if_pos S,Stat,if_pos T]

theorem c30rTod5_true_stationary_recenter_has_no_independent_lower_time_source
    (G : Cov2) (x : SpaceModel) (j : ActualGraphFullJet) :
    actualGraphVerticalOriginalLowerSource (c30rTod5ActualCenteredStationaryMetric G x) j=0 := by
  let G₁ := c30rTod5ActualCenteredStationaryMetric G x
  have time (i : Ix4) : actualGraphVerticalFrozenJetTimeSource G₁ i j=0 := by
    have R : (fun a : ℝ=>actualGraphVerticalFrozenJetFlux G₁ i (j.1,a,j.2.2))=
        (fun _ : ℝ=>actualGraphVerticalFrozenJetFlux G₁ i (j.1,0,j.2.2)) := by
      funext a
      simp only [G₁,actualGraphVerticalFrozenJetFlux,actualGraphVerticalPhysicalFlux,
        chartVolumeDensity,stationaryGraphNormalCoord,stationaryGraphPressure,c30rTod5ActualCenteredStationaryMetric,
        ContinuousLinearEquiv.apply_symm_apply]
    unfold actualGraphVerticalFrozenJetTimeSource
    rw [R]
    exact congrArg (fun L : ℝ→L[ℝ]ℝ=>L 1)
      (hasFDerivAt_const (c:=actualGraphVerticalFrozenJetFlux G₁ i (j.1,0,j.2.2)) j.2.1).fderiv
  change actualGraphVerticalOriginalLowerSource G₁ j=0
  simp only [actualGraphVerticalOriginalLowerSource,time,zero_mul,Finset.sum_const_zero,sub_zero]

/-- Recentring both the bad orbit's angular-space point and its
height preserves the original spacelike pressure and the original
full classical maximal equation. This uses the very same native
model; nothing is assumed about the size of the stationary slopes.
The actual Appendix flux is translated, not a replacement equation. -/
theorem c30rTod5_the_centered_finite_graph_carries_exactly_its_original_pressure_and_stationary_maximal_current
    (G : Cov2) (u : SpaceModel→ℝ) (x : SpaceModel) (h : ℝ)
    (U : Set SpaceModel) (Uo : IsOpen U)
    (stat : ∀ y∈U,∀ b,G (actualAxisRepack.symm (0,y))=G (actualAxisRepack.symm (b,y)))
    (Sym : ∀ y∈U,(G (actualAxisRepack.symm (0,y))).transpose=G (actualAxisRepack.symm (0,y)))
    (uc : ∀ y∈U,DifferentiableAt ℝ u y)
    (law : ∀ y∈U,∑ i : Ix3,chartDirectional (endUnitAxis i)
      (actualGraphVerticalFrozenJetFlux G i.succ∘actualGraphFullJetDisplay u) y=0)
    (y : SpaceModel) (Y : x+y∈U) :
    let w := fun z=>u (x+z)-h
    let G₁ := c30rTod5ActualCenteredStationaryMetric G x
    stationaryGraphPressure G₁ (actualGraphVerticalPhysicalSlope w) (actualGraphTiltedRepackImmersion w y)=
      stationaryGraphPressure G (actualGraphVerticalPhysicalSlope u) (actualGraphTiltedRepackImmersion u (x+y)) ∧
    (∑ i : Ix3,chartDirectional (endUnitAxis i)
      (actualGraphVerticalFrozenJetFlux G₁ i.succ∘actualGraphFullJetDisplay w) y)=0 ∧
    actualGraphVerticalOriginalLowerSource G₁ (actualGraphFullJetDisplay w y)=0 := by
  intro w G₁
  let τ := fun z : SpaceModel=>x+z
  have τD (p : SpaceModel) : HasFDerivAt τ (ContinuousLinearMap.id ℝ SpaceModel) p :=
    (hasFDerivAt_id p).const_add x
  have rwD (p : SpaceModel) (P : τ p∈U) : fderiv ℝ w p=fderiv ℝ u (τ p) := by
    exact (((uc (τ p) P).hasFDerivAt.comp p (τD p)).sub_const h).fderiv.trans
      (ContinuousLinearMap.comp_id _)
  have P₀ : G₁ (actualGraphTiltedRepackImmersion w y)=G (actualGraphTiltedRepackImmersion u (τ y)) := by
    have Z : (actualAxisRepack (actualGraphTiltedRepackImmersion w y)).2=y := by
      simp only [actualGraphTiltedRepackImmersion,ContinuousLinearEquiv.apply_symm_apply]
    have S : (G (actualAxisRepack.symm (0,x+(actualAxisRepack (actualGraphTiltedRepackImmersion w y)).2))).transpose=
        G (actualAxisRepack.symm (0,x+(actualAxisRepack (actualGraphTiltedRepackImmersion w y)).2)) := by
      rw [Z]
      exact Sym (τ y) Y
    change c30rTod5ActualCenteredStationaryMetric G x (actualGraphTiltedRepackImmersion w y)=_
    rw [c30rTod5_centered_stationary_metric_exactly_keeps_the_original_matrix_on_its_actual_room G x _ S,Z]
    exact stat (τ y) Y (u (τ y))
  have df : actualGraphVerticalPhysicalSlope w (actualGraphTiltedRepackImmersion w y)=
      actualGraphVerticalPhysicalSlope u (actualGraphTiltedRepackImmersion u (τ y)) := by
    funext i
    change horizonWrittenDualVector (fderiv ℝ w (actualAxisRepack (actualGraphTiltedRepackImmersion w y)).2) i =
      horizonWrittenDualVector (fderiv ℝ u (actualAxisRepack (actualGraphTiltedRepackImmersion u (τ y))).2) i
    simp only [actualGraphTiltedRepackImmersion,ContinuousLinearEquiv.apply_symm_apply,rwD y Y]
  refine ⟨?_,?_,c30rTod5_true_stationary_recenter_has_no_independent_lower_time_source G x _⟩
  · unfold stationaryGraphPressure
    rw [P₀,df]
  · have tg : ∀ᶠ z in 𝓝 y,τ z∈U := ((τD y).continuousAt.tendsto).eventually (Uo.eventually_mem Y)
    have flux (i : Ix3) :
        actualGraphVerticalFrozenJetFlux G₁ i.succ∘actualGraphFullJetDisplay w =ᶠ[𝓝 y]
          (actualGraphVerticalFrozenJetFlux G i.succ∘actualGraphFullJetDisplay u)∘τ := by
      filter_upwards [tg] with z Z
      change actualGraphVerticalFrozenJetFlux G₁ i.succ (z,w z,horizonWrittenDualVector (fderiv ℝ w z))=
        actualGraphVerticalFrozenJetFlux G i.succ (τ z,u (τ z),horizonWrittenDualVector (fderiv ℝ u (τ z)))
      rw [rwD z Z]
      exact c30rTod5_true_stationary_recenter_keeps_every_frozen_flux_on_the_same_physical_spatial_label
        G x z _ i.succ (w z) (u (τ z)) (Sym (τ z) Z) (stat (τ z) Z _)
    have trans (i : Ix3) :
        chartDirectional (endUnitAxis i) (actualGraphVerticalFrozenJetFlux G₁ i.succ∘actualGraphFullJetDisplay w) y=
        chartDirectional (endUnitAxis i) (actualGraphVerticalFrozenJetFlux G i.succ∘actualGraphFullJetDisplay u) (τ y) := by
      let F := actualGraphVerticalFrozenJetFlux G i.succ∘actualGraphFullJetDisplay u
      change fderiv ℝ (actualGraphVerticalFrozenJetFlux G₁ i.succ∘actualGraphFullJetDisplay w) y (endUnitAxis i)=
        fderiv ℝ F (τ y) (endUnitAxis i)
      rw [(flux i).fderiv_eq]
      have tr := fderiv_comp_add_left (𝕜:=ℝ) (f:=F) (x:=y) x
      change fderiv ℝ (F∘τ) y=fderiv ℝ F (τ y) at tr
      rw [tr]
    exact (Finset.sum_congr rfl (fun i _=>trans i)).trans (law (τ y) Y)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_true_stationary_recenter_keeps_every_frozen_flux_on_the_same_physical_spatial_label
#print axioms EMClassification.Tod4.c30rTod5_true_stationary_recenter_has_no_independent_lower_time_source
#print axioms EMClassification.Tod4.c30rTod5_the_centered_finite_graph_carries_exactly_its_original_pressure_and_stationary_maximal_current
