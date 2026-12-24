import C30RTod5TheSameActuallySolvedOldGraphSuppliesAllItsOwnSmoothOuterWeakTestsWithTheTrueStationaryCurrentR5

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {X:Type*}[TopologicalSpace X][ChartedSpace SpaceModel X]
 [IsManifold CutModel ∞ X][T2Space X][MeasurableSpace X][BorelSpace X]
 [Nonempty X][SecondCountableTopology X][CompactSpace X][PreconnectedSpace X]

set_option maxHeartbeats 0 in
/-- The actual smooth weak tests of the old solved graph are tested
against the two prescribed physical Cartesian annuli. Their native
density cancels exactly, so the comparison uses a single unweighted
Cartesian flux. The static remaining part is not recharted. -/
theorem c30rTod5_the_same_solved_physical_old_height_gives_the_nonpositive_weak_cartesian_flux_in_both_of_its_equal_actual_outer_annuli
    (A:ActualSpatialMetricAtlas X)[IsFiniteMeasure A.volume]
    (D:ActualFillingNativeADMAtlas A)(s:ℝ)(u v:X→ℝ)
    (U:ContMDiff CutModel RModel ∞ u)(V:ContMDiff CutModel RModel ∞ v)
    (he:∀x,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart x).symm (A.chart x).target)
    (P:D.pressureAdmissible s u)(zero:actualFillingCompactADMPhysicalResidual A D s u=0)
    (B:ℝ)(Bp:0<B)(localized:∀x,|v x|≤B ∨ v=ᶠ[𝓝 x] u)
    (p:Bool→X)(S:Bool→Set X)(ann:Set SpaceModel)
    (ms:∀ b,MeasurableSet (S b))(sub:∀ b,S b⊆(A.chart (p b)).source)
    (apart:Disjoint (S true) (S false))
    (setRead:∀b,(A.chart (p b)) '' (S b)=ann)
    (cutoff:∀b x,x∈S b→v x=u x)
    (w:SpaceModel→ℝ)(G:Cov2)(z:SpaceModel→SpaceTimeModel)
    (heightRead:∀b y,y∈ann→u∘(A.chart (p b)).symm=ᶠ[𝓝 y] w)
    (metricRead:∀b y,y∈ann→D.metricAt s (p b) (actualFillingNativeADMRead (p b) y)=G (z y)):
    let R:=D.registerSameHeight s u
      (fun p=>(contMDiffOn_iff_contDiffOn.mp (U.comp_contMDiffOn (he p))).of_le (by simp)) P
    let flux (x:X):=∑ i:Ix3,
      chartDirectional (endUnitAxis i) (u∘(A.chart x).symm) (A.chart x x)*
        R.current.field x (A.chart x x) i
    let pair (y:SpaceModel):=if B < |w y| then ∑i:Ix3,
      fderiv ℝ w y (endUnitAxis i)*
        stationaryGraphSpatialFlux G (fun _ j=>fderiv ℝ w y (endUnitAxis j)) (z y) i else 0
    (∀x,x∉S true∪S false→|v x|≤B ∨ 0≤flux x)→
    (∫y in ann,pair y)≤0:=by
  intro R flux pair static
  obtain ⟨F,I,chart,test⟩:=
    c30rTod5_the_actual_maximal_graph_on_its_closed_filling_owns_its_padded_end_tests_and_the_same_continuous_flux_in_every_original_chart
      A D s u v U V he P zero B localized
  let Fclip:X→ℝ:=fun x=>if B < |v x| then flux x else 0
  have vm:Measurable v:=V.continuous.measurable
  have cm:Measurable Fclip:=
    Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp vm))
      F.measurable measurable_const
  have copy(b:Bool):(∫x in S b,Fclip x ∂A.volume)=∫y in ann,pair y:=by
    rw [A.volume_chart_integral (p b) (ms b) (sub b) Fclip cm,setRead b]
    apply setIntegral_congr_fun
    · rw [←setRead b]
      exact nullArea_regular_image_borel _ (ms b) (sub b)
    · intro y hy
      obtain ⟨x,Xx,Y⟩:=show y∈(A.chart (p b)) '' S b from (setRead b).symm ▸ hy
      have zy:(A.chart (p b)).symm y=x:=Y ▸ (A.chart (p b)).left_inv (sub b Xx)
      have yu:w y=u x:=by
        have a:((u∘(A.chart (p b)).symm) y)=w y:=(heightRead b y hy).eq_of_nhds
        rw [Function.comp_apply,zy] at a
        exact a.symm
      have yp:0<actualHorizontalChartDensity (A.metric (p b)) y:=
        Y ▸ Real.sqrt_pos.2 (A.metricPositive (p b) _ ((A.chart (p b)).map_source (sub b Xx)))
      have read:=chart (p b) x (sub b Xx)
      dsimp only at read
      rw [Y] at read
      have slopeRead(i:Ix3):
          actualFillingNativeGraphSlope A u (p b) (actualFillingNativeADMRead (p b) y) i=
            fderiv ℝ w y (endUnitAxis i):=by
        unfold actualFillingNativeGraphSlope actualFillingNativeADMRead chartDirectional
        rw [ContinuousLinearEquiv.apply_symm_apply,(heightRead b y hy).fderiv_eq]
      have sf(i:Ix3):
          stationaryGraphSpatialFlux (D.metricAt s (p b)) (actualFillingNativeGraphSlope A u (p b))
             (actualFillingNativeADMRead (p b) y) i=
          stationaryGraphSpatialFlux G (fun _ j=>fderiv ℝ w y (endUnitAxis j)) (z y) i:=by
        unfold stationaryGraphSpatialFlux stationaryGraphNormalCoord stationaryGraphPressure chartVolumeDensity
        simp only [metricRead b y hy,slopeRead]
      have diff(i:Ix3):chartDirectional (endUnitAxis i) (u∘(A.chart (p b)).symm) y=
          fderiv ℝ w y (endUnitAxis i):=by
        unfold chartDirectional
        rw [(heightRead b y hy).fderiv_eq]
      change actualHorizontalChartDensity (A.metric (p b)) y * Fclip ((A.chart (p b)).symm y)=pair y
      rw [zy]
      simp only [Fclip,pair,cutoff b x Xx,yu]
      by_cases t:B < |u x|
      · simp only [if_pos t]
        dsimp only [flux,R]
        rw [read]
        simp only [diff,sf]
        field_simp [yp.ne']
      · simp [t]
  have eq:(∫x in S true,Fclip x ∂A.volume)=(∫x in S false,Fclip x ∂A.volume):=
    (copy true).trans (copy false).symm
  have out:∀x,x∉S true∪S false→|v x|≤B ∨ 0≤flux x:=static
  have I₀:=c30rTod5_the_actual_reflected_outer_annular_flux_of_one_page_is_nonpositive_without_recharting_the_other_physical_points
    A.volume (S true) (S false) (ms true) (ms false) apart v flux vm I B Bp
    (fun n=>test _ (one_div_pos.mpr (by positivity))) eq out
  exact (copy true) ▸ I₀

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_solved_physical_old_height_gives_the_nonpositive_weak_cartesian_flux_in_both_of_its_equal_actual_outer_annuli
