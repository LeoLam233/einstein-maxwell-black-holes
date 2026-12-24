import C30RTod5TheSameSharpComparisonReservePaysTheOriginalFiniteNormalInItsTrueTiltR2
import C30RTod5TheOriginalRecenteredBadRoomsPayTheStationaryLapseOnEveryTrueCompactPieceR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

attribute [local irreducible] chartB stationaryGraphNormalCoord
  actualGraphImmersionMaximalGauge

/-- On the same native physical compact room, the bounded angle with
the fixed true sharp clock produces genuine finite implicit regraph
data at every arbitrary moving bad-lapse height. The centered metric
is exactly the stationary metric seen over the original orbit
labels. The old Killing lapse is the same measured scalar before
and after centering. -/
theorem c30rTod5_the_same_finite_sharp_graph_yields_actual_centered_regraph_data_without_a_stationary_slope_bound
    (G : Cov2) (u : SpaceModel→ℝ) (x : SpaceModel) (h : ℝ)
    (V O : Set SpaceModel) (Vo : IsOpen V) (Oo : IsOpen O)
    (inside : MapsTo (fun y=>x+y) O V)
    (uc : ContDiffOn ℝ ∞ u V)
    (stat : ∀ y∈V,∀ b,G (actualAxisRepack.symm (0,y))=G (actualAxisRepack.symm (b,y)))
    (law : ∀ y∈V,∑ i : Ix3,chartDirectional (endUnitAxis i)
      (actualGraphVerticalFrozenJetFlux G i.succ∘actualGraphFullJetDisplay u) y=0)
    (price : ∀ y∈V,0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope u)
      (actualGraphTiltedRepackImmersion u y))
    (v : SpaceModel) (σ : SpaceTimeModel→ℝ) (a b c L M δ : ℝ)
    (M0 : 0≤M) (δ0 : 0<δ) :
    let U := (fun z : SpaceTimeModel=>(actualAxisRepack z).2) ⁻¹' V
    let W := actualAxisRepack.symm ((1:ℝ),v)
    let T := c30rLead14TrueObserverJetConstant a b c L
    let P := Real.sqrt (2*(b+2*T^2))*M
    (∀ i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U) →
    (∀ z∈U,(G z).det<0 ∧ (G z).transpose=G z ∧
      ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,chartB G z a b=graphMinkowskiPair (J a) (J b)) →
    (∀ z∈U,chartB G z W W≤ -δ^2 ∧ 0<fderiv ℝ σ z W) →
    (∀ y∈V,
      let q := actualGraphTiltedRepackImmersion u y
      let n := stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope u) q
      let angle := -chartB G q n (graphActualTemporalObserver G σ q)
      ContDiffAt ℝ 3 σ q ∧ C30RLead14OriginalWeightedReserve G σ q a b c L ∧ 0<angle ∧ angle≤M) →
    ∀ y∈O,
      let G₀ := c30rTod5ActualCenteredStationaryMetric G x
      let w := fun y=>u (x+y)-h
      let j := actualGraphTiltedRepackImmersion w
      let ν := stationaryGraphNormalCoord G₀ (actualGraphVerticalPhysicalSlope w)
      let q := actualGraphTiltedRepackImmersion u (x+y)
      let n := stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope u) q
      ContDiffAt ℝ ∞ w y ∧ C30RLead14OneActualOldGraphNormalPrice G₀ w v y a P δ ∧
      actualGraphImmersionMaximalGauge G₀ j (ν∘j) y=0 ∧
      -chartB G₀ (j y) (ν (j y)) (eAxis 0)= -chartB G q n (eAxis 0) := by
  intro U W T P gSmooth geom time angle
  let G₀ : Cov2 := c30rTod5ActualCenteredStationaryMetric G x
  let w : SpaceModel→ℝ := fun y=>u (x+y)-h
  let R : SpaceTimeModel→SpaceTimeModel := fun z=>actualAxisRepack.symm (0,x+(actualAxisRepack z).2)
  let U₁ := R ⁻¹' U
  have rSmooth : ContDiff ℝ ∞ R :=
    actualAxisRepack.symm.contDiff.comp (contDiff_const.prodMk
      (contDiff_const.add (contDiff_snd.comp actualAxisRepack.contDiff)))
  have Uo : IsOpen U := Vo.preimage (continuous_snd.comp actualAxisRepack.continuous)
  have U₁o : IsOpen U₁ := Uo.preimage rSmooth.continuous
  have read (z : SpaceTimeModel) (Z : z∈U₁) : G₀ z=G (R z) :=
    c30rTod5_centered_stationary_metric_exactly_keeps_the_original_matrix_on_its_actual_room
      G x z (geom (R z) Z).2.1
  have RSmooth (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>G₀ z i j) U₁ :=
    ((gSmooth i j).comp rSmooth.contDiffOn (fun _ Z=>Z)).congr
      (fun z Z=>congrArg (fun m : Matrix Ix4 Ix4 ℝ=>m i j) (read z Z))
  have D₁ (z : SpaceTimeModel) (Z : z∈U₁) : (G₀ z).det<0 := (read z Z).symm ▸ (geom (R z) Z).1
  have Lor (z : SpaceTimeModel) (Z : z∈U₁) :
      ∃ F : SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀ a b,chartB G₀ z a b=graphMinkowskiPair (F a) (F b) := by
    obtain ⟨F,E⟩ := (geom (R z) Z).2.2
    refine ⟨F,fun a b=>?_⟩
    simpa only [chartB_eval,read z Z] using E a b
  have Wtime (z : SpaceTimeModel) (Z : z∈U₁) : chartB G₀ z W W<0 := by
    have E : chartB G₀ z W W=chartB G (R z) W W := by simp only [chartB_eval,read z Z]
    rw [E]
    exact (time (R z) Z).1.trans_lt (neg_lt_zero.mpr (sq_pos_of_pos δ0))
  have Map : MapsTo (actualGraphTiltedRepackImmersion w) O U₁ := by
    intro y Y
    change (actualAxisRepack (R (actualGraphTiltedRepackImmersion w y))).2∈V
    simpa only [R,actualGraphTiltedRepackImmersion,ContinuousLinearEquiv.apply_symm_apply] using inside Y
  have Sym (y : SpaceModel) (Y : y∈V) :
      (G (actualAxisRepack.symm (0,y))).transpose=G (actualAxisRepack.symm (0,y)) :=
    (geom _ (by simpa only [U,mem_preimage,ContinuousLinearEquiv.apply_symm_apply] using Y)).2.1
  obtain ⟨wc,center⟩ :=
    c30rTod5_the_same_sharp_stationary_maximal_current_pays_its_real_centered_shape_and_original_signed_lapse
      G u x h V O Vo Oo inside uc stat Sym law price U₁ U₁o W RSmooth D₁ Lor Wtime Map
  intro y Y
  dsimp only
  let q : SpaceTimeModel := c30rLead14OldGraphEvent u (x+y)
  let z : SpaceTimeModel := c30rLead14OldGraphEvent w y
  have readq : actualGraphTiltedRepackImmersion u (x+y)=q := rfl
  have Q : q∈U := by
    change (actualAxisRepack q).2∈V
    simpa only [q,c30rLead14OldGraphEvent,ContinuousLinearEquiv.apply_symm_apply] using inside Y
  have sameSlopeField (f : SpaceModel→ℝ) :
      actualGraphVerticalPhysicalSlope f=c30rLead14OldGraphSlope f := by
    funext p i
    let t : SpaceModel := (actualAxisRepack p).2
    have A := congrFun (c30rLead14_true_tilted_written_slope_at_the_graph f t) i
    change horizonWrittenDualVector (fderiv ℝ f
      (actualAxisRepack (c30rLead14OldGraphEvent f t)).2) i=fderiv ℝ f t (endUnitAxis i) at A
    change horizonWrittenDualVector (fderiv ℝ f t) i=fderiv ℝ f t (endUnitAxis i)
    simpa only [c30rLead14OldGraphEvent,ContinuousLinearEquiv.apply_symm_apply] using A
  obtain ⟨σd,R₀,AP,AB⟩ := angle (x+y) (inside Y)
  have PP : 0<stationaryGraphPressure G (c30rLead14OldGraphSlope u) q := by
    simpa only [sameSlopeField u,readq] using price (x+y) (inside Y)
  have F : C30RLead14OneActualOldGraphNormalPrice G u v (x+y) a P δ :=
    c30rTod5_the_actual_fixed_sharp_observer_reserve_pays_the_same_finite_graphs_native_tilted_price
      G σ u v (x+y) U Uo gSmooth (fun z Z=>isUnit_iff_ne_zero.mpr (geom z Z).1.ne)
      a b c L M δ M0 δ0 Q σd R₀ (geom q Q).2.1 PP (geom q Q).2.2 (time q Q).1 (time q Q).2
      (by simpa only [sameSlopeField u,readq] using AP)
      (by simpa only [sameSlopeField u,readq] using AB)
  obtain ⟨π,mg,norm,_,eq,lapse⟩ := center y Y
  have mg' : G₀ z=G q := by
    change G₀ z=G q at mg
    exact mg
  have E : stationaryGraphNormalCoord G₀ (c30rLead14OldGraphSlope w) z=
      stationaryGraphNormalCoord G (c30rLead14OldGraphSlope u) q := by
    rw [←sameSlopeField w,←sameSlopeField u]
    change stationaryGraphNormalCoord G₀ (actualGraphVerticalPhysicalSlope w) z=
      stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope u) q at norm
    exact norm
  have B (a b : SpaceTimeModel) : chartB G₀ z a b=chartB G q a b := by
    simp only [chartB_eval,mg']
  have D0 : IsUnit (G₀ z).det := by rw [mg']; exact F.det
  have P0 : 0<stationaryGraphPressure G₀ (c30rLead14OldGraphSlope w) z := by
    rw [←sameSlopeField w]
    change 0<stationaryGraphPressure G₀ (actualGraphVerticalPhysicalSlope w) z at π
    exact π
  have A0 (i j : Ix4) : |G₀ z i j|≤a := by rw [mg']; exact F.metricPrice i j
  have N0 : actualGraphWrittenCoordinateBound P
      (stationaryGraphNormalCoord G₀ (c30rLead14OldGraphSlope w) z) := by
    rw [E]
    exact F.normalPrice
  have T0 : chartB G₀ z W W≤ -δ^2 := (B W W).trans_le F.timePrice
  have price₀ : C30RLead14OneActualOldGraphNormalPrice G₀ w v y a P δ := by
    refine ⟨c30rTod5_centered_actual_metric_keeps_symmetry_even_on_unused_total_values G x z,
      D0,P0,A0,N0,T0,?_⟩
    obtain ⟨J,Jmetric,Jnormal,Jtime⟩ := F.frame
    exact ⟨J,fun a b=>(B a b).trans (Jmetric a b),by rw [E]; exact Jnormal,Jtime⟩
  exact ⟨wc.contDiffAt (Oo.mem_nhds Y),price₀,eq,lapse⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_finite_sharp_graph_yields_actual_centered_regraph_data_without_a_stationary_slope_bound
