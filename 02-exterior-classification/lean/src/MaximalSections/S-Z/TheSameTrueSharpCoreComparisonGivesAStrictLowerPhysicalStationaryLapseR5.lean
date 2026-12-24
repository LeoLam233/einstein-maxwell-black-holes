import C30RTod5TheTrueSharpCompactComparisonAndFiniteEquationExcludeEveryBadHeightR5
import C30RTod5ThePhysicalSharpClockAndOneTrueFixedComparisonActuallyProduceTheLocalCompactOrbitRoomR5

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

/-- A compact block of the same true sharp exterior cannot carry
a sequence with positive finite Killing lapses tending to zero.
The highest-bad-height argument is applied to real affine regraphs
of the original finite solutions, using the fixed comparison clock
rather than the stationary time. It is valid at the zero parameter.
Zero lapse is never excluded by confusing a tilted graph derivative
with a derivative of the original stationary height. -/
theorem c30rTod5_the_actual_sharp_core_equations_and_fixed_comparison_rooms_pay_their_own_positive_stationary_lapse_floor
    (G : ℝ→Cov2) (t : ℕ→ℝ) (s : ℝ) (ts : Tendsto t atTop (𝓝 s))
    (u L : ℕ→SpaceModel→ℝ) (V : Set SpaceModel) (Vo : IsOpen V)
    (K : Set SpaceModel) (Kc : IsCompact K) (KV : K⊆V)
    (N : ℕ) (lo hi : ℝ) (height : ∀ n≥N,∀ y∈V,u n y∈Icc lo hi)
    (uc : ∀ n≥N,ContDiffOn ℝ ∞ (u n) V)
    (law : ∀ n≥N,∀ y∈V,∑ i : Ix3,chartDirectional (endUnitAxis i)
      (actualGraphVerticalFrozenJetFlux (G (t n)) i.succ∘actualGraphFullJetDisplay (u n)) y=0)
    (pressure : ∀ n≥N,∀ y∈V,0<stationaryGraphPressure (G (t n))
      (actualGraphVerticalPhysicalSlope (u n)) (actualGraphTiltedRepackImmersion (u n) y))
    (nonnegative : ∀ n y,0≤L n y)
    (read : ∀ n≥N,∀ y∈V,
      let z := actualGraphTiltedRepackImmersion (u n) y
      L n y= -chartB (G (t n)) z
        (stationaryGraphNormalCoord (G (t n)) (actualGraphVerticalPhysicalSlope (u n)) z) (eAxis 0))
    (rooms : ∀ x∈K,Nonempty (C30RTod5SharpCoreComparisonOrbitRoom G t u s x V N))
    (ε : ℕ→ℝ) (en : Antitone ε) (εp : ∀ k,0<ε k) (εL : Tendsto ε atTop (𝓝 0)) :
    ∃ k≥N,0<ε k ∧ ∀ n≥k,∀ x∈K,ε k<L n x := by
  apply c30rTod5_the_true_finite_recentered_graphs_discharge_the_bad_height_argument_on_the_entire_compact_piece
    u L ε en εp εL nonnegative K Kc N lo hi
  · intro x X
    filter_upwards [Vo.eventually_mem (KV X)] with y Y
    exact fun n nN=>height n nN y Y
  · intro x X h i q il ql ll
    obtain ⟨R⟩ := rooms x X
    let O := (fun y : SpaceModel=>x+y) ⁻¹' R.V
    let j := fun z : SpaceTimeModel=>(x+(actualAxisRepack z).2)
    let j₀ := fun z : ℝ×SpaceTimeModel=>(z.1,actualAxisRepack.symm ((0:ℝ),j z.2))
    let U := j₀ ⁻¹' (R.J×ˢ((fun z : SpaceTimeModel=>(actualAxisRepack z).2) ⁻¹' R.V))
    let F := fun t=>c30rTod5ActualCenteredStationaryMetric (G t) x
    let w := actualAxisRepack.symm ((1:ℝ),R.v)
    let B := Real.sqrt (2*(R.b+2*(c30rLead14TrueObserverJetConstant R.a R.b R.c R.L)^2))*R.M
    have jSmooth : ContDiff ℝ ∞ j := contDiff_const.add (contDiff_snd.comp actualAxisRepack.contDiff)
    have j₀Smooth : ContDiff ℝ ∞ j₀ :=
      contDiff_fst.prodMk (actualAxisRepack.symm.contDiff.comp
        (contDiff_const.prodMk (jSmooth.comp contDiff_snd)))
    have Oₒ : IsOpen O := R.openV.preimage (continuous_const.add continuous_id)
    have Uₒ : IsOpen U := (R.openJ.prod (R.openV.preimage
      (continuous_snd.comp actualAxisRepack.continuous))).preimage j₀Smooth.continuous
    have o0 : (0:SpaceModel)∈O := by
      change x+0∈R.V
      rw [add_zero]
      exact R.xV
    have member (z : ℝ×SpaceTimeModel) :
        z∈U↔z.1∈R.J∧j z.2∈R.V := by
      change (z.1∈R.J∧(actualAxisRepack (actualAxisRepack.symm ((0:ℝ),j z.2))).2∈R.V)↔_
      simp only [ContinuousLinearEquiv.apply_symm_apply]
    have q0 : (s,0)∈U := (member _).mpr ⟨R.sJ,by
      change x+(actualAxisRepack (0:SpaceTimeModel)).2∈R.V
      rw [map_zero,Prod.snd_zero,add_zero]
      exact R.xV⟩
    have exactG (z : ℝ×SpaceTimeModel) (Z : z∈U) :
        F z.1 z.2=G z.1 (actualAxisRepack.symm (0,j z.2)) :=
      c30rTod5_centered_stationary_metric_exactly_keeps_the_original_matrix_on_its_actual_room
        (G z.1) x z.2 ((R.real z.1 ((member z).mp Z).1 (j z.2) ((member z).mp Z).2 0).2.1)
    have metricSmooth (a b : Ix4) : ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>F z.1 z.2 a b) U :=
      ((R.jet a b).comp j₀Smooth.contDiffOn (fun _ Z=>Z)).congr
        (fun z Z=>congrArg (fun m : Matrix Ix4 Ix4 ℝ=>m a b) (exactG z Z))
    have det (z : ℝ×SpaceTimeModel) (Z : z∈U) : (F z.1 z.2).det<0 := by
      rw [exactG z Z]
      exact (R.real z.1 ((member z).mp Z).1 (j z.2) ((member z).mp Z).2 0).1
    have sym (t : ℝ) (z : SpaceTimeModel) : (F t z).transpose=F t z :=
      c30rTod5_centered_actual_metric_keeps_symmetry_even_on_unused_total_values (G t) x z
    have frame (z : ℝ×SpaceTimeModel) (Z : z∈U) :
        ∃ F₀ : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
          ∀ a b,chartB (F z.1) z.2 a b=graphMinkowskiPair (F₀ a) (F₀ b) := by
      obtain ⟨A,T⟩ := (R.real z.1 ((member z).mp Z).1 (j z.2) ((member z).mp Z).2 0).2.2
      exact ⟨A,fun a b=>by simpa only [chartB_eval,exactG z Z] using T a b⟩
    have time (z : ℝ×SpaceTimeModel) (Z : z∈U) : chartB (F z.1) z.2 w w<0 := by
      have eq : chartB (F z.1) z.2 w w=chartB (G z.1) (actualAxisRepack.symm (0,j z.2)) w w := by
        simp only [chartB_eval,exactG z Z]
      rw [eq]
      exact (R.time z.1 ((member z).mp Z).1 (j z.2) ((member z).mp Z).2 0).1.trans_lt
        (neg_lt_zero.mpr (sq_pos_of_pos R.δ0))
    have stat : ∃ m : SpaceModel→Matrix Ix4 Ix4 ℝ,
        ∀ z∈(fun z=>(s,z)) ⁻¹' U,F s z=m (actualAxisRepack z).2 := by
      refine ⟨fun y=>G s (actualAxisRepack.symm (0,x+y)),?_⟩
      intro z Z
      exact exactG (s,z) Z
    refine ⟨F,U,O,t∘i,s,R.v,R.a,B,R.δ,Uₒ,Oₒ,o0,R.a0,mul_nonneg (Real.sqrt_nonneg _) R.M0,
      R.δ0,metricSmooth,det,sym,frame,ts.comp il,q0,time,stat,?_⟩
    filter_upwards [il.eventually (eventually_ge_atTop N),(ts.comp il).eventually (R.openJ.eventually_mem R.sJ)] with n nN nJ
    let W := (fun z : SpaceTimeModel=>(actualAxisRepack z).2) ⁻¹' R.V
    have actual (z : SpaceTimeModel) (Z : z∈W) :
        (G (t (i n)) z).det<0 ∧ (G (t (i n)) z).transpose=G (t (i n)) z ∧
          ∃ A : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
            ∀ a b,chartB (G (t (i n))) z a b=graphMinkowskiPair (A a) (A b) := by
      have F := R.real (t (i n)) nJ (actualAxisRepack z).2 Z (actualAxisRepack z).1
      simpa only [Prod.eta,ContinuousLinearEquiv.symm_apply_apply] using F
    have time₀ (z : SpaceTimeModel) (Z : z∈W) :
        chartB (G (t (i n))) z w w≤ -R.δ^2 ∧ 0<fderiv ℝ R.σ z w := by
      have H := R.time (t (i n)) nJ (actualAxisRepack z).2 Z (actualAxisRepack z).1
      simpa only [Prod.eta,ContinuousLinearEquiv.symm_apply_apply] using H
    have gs (i' j' : Ix4) : ContDiffOn ℝ ∞ (fun z=>G (t (i n)) z i' j') W :=
      (R.jet i' j').comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ Z=>⟨nJ,Z⟩)
    have ans :=
      c30rTod5_the_same_finite_sharp_graph_yields_actual_centered_regraph_data_without_a_stationary_slope_bound
        (G (t (i n))) (u (i n)) x h R.V O R.openV Oₒ (fun _ Y=>Y) ((uc _ nN).mono R.sub)
        (R.stat _ nJ) (fun y Y=>law _ nN y (R.sub Y)) (fun y Y=>pressure _ nN y (R.sub Y))
        R.v R.σ R.a R.b R.c R.L R.M R.δ R.M0 R.δ0 gs actual time₀ (R.weighted _ nN nJ)
    intro y Y w₀ z p ν
    obtain ⟨ws,price,eq,ls⟩ := ans y Y
    have spatial : (actualAxisRepack z).2=y := by
      simp only [z,actualGraphTiltedRepackImmersion,ContinuousLinearEquiv.apply_symm_apply]
    have In : (t (i n),z)∈U := (member _).mpr ⟨nJ,by
      change x+(actualAxisRepack z).2∈R.V
      rwa [spatial]⟩
    refine ⟨ws,price,In,eq,(read _ nN (x+y) (R.sub Y)).trans ls.symm⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_sharp_core_equations_and_fixed_comparison_rooms_pay_their_own_positive_stationary_lapse_floor
