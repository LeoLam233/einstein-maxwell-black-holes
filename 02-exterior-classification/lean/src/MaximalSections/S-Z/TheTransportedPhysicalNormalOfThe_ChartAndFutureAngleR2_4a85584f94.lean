import C30RTod5NativeStationaryWeightedRoomR4
import C30RTod5TheOriginalTransportedUnitNormalOfTheSameFiniteRegraphPaysItsTrueRegularPressureWithoutAnIndependentNormalFieldR2
import C30RLead14FutureClockOrientationR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- The actual temporal observer and the transported old unit normal
are in the same true cone, since both pair negatively with the
same physical comparison tube's timelike unit-time direction.
There is no regularity or sign assumption on the Killing field. -/
theorem c30rTod5_the_true_regraph_normal_and_temporal_wall_observer_have_the_same_future_unit_angle_from_the_same_physical_time_leg
    (G:Cov2)(φ:SpaceTimeModel→ℝ)(z n T:SpaceTimeModel)
    (D:IsUnit (G z).det)(Sym:(G z).transpose=G z)
    (Q:0<graphActualClockSquare G φ z)(N:chartB G z n n= -1)
    (Tn:chartB G z T T<0)(nT:chartB G z n T<0)
    (t:0<fderiv ℝ φ z T)
    (I:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (eq:∀u v,chartB G z u v=graphMinkowskiPair (I u) (I v)):
    1≤ -chartB G z n (graphActualTemporalObserver G φ z):=by
  let W:=graphActualTemporalObserver G φ z
  have Wn:chartB G z W W= -1:=actualGraph_temporalObserver_unit G φ z D Q
  have Wt:chartB G z T W<0:=by
    rw [show W=graphActualTemporalObserver G φ z from rfl,
      c30rLead14_actual_clock_observer_pairs_with_the_original_clock G φ z T D]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.rpow_pos_of_pos Q _)) t
  have tr:graphMinkowskiPair (I T) (I T)<0:=eq T T ▸ Tn
  have nr:graphMinkowskiPair (I n) (I n)<0:=by rw [←eq,N];norm_num
  have wr:graphMinkowskiPair (I W) (I W)<0:=by rw [←eq,Wn];norm_num
  obtain pos|neg:=c30rLead14_minkowski_negative_pair_has_the_same_time_sign
    (I n) (I T) nr tr (eq n T ▸ nT)
  · obtain good|bad:=c30rLead14_minkowski_negative_pair_has_the_same_time_sign
      (I T) (I W) tr wr (eq T W ▸ Wt)
    · exact c30rLead14_actual_future_vertical_has_its_own_uniform_normal_pair_floor
        G z n W I eq (fun a b=>c30rLead14_written_symm_of_same_matrix G z a b
          (fun i j=>(congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M i j) Sym).symm)) N pos.1 good.2
        1 zero_lt_one (by rw [Wn];norm_num)
    · exact (lt_asymm pos.2 bad.1).elim
  · obtain bad|good:=c30rLead14_minkowski_negative_pair_has_the_same_time_sign
      (I T) (I W) tr wr (eq T W ▸ Wt)
    · exact (lt_asymm bad.1 neg.2).elim
    · let J:=I.trans (ContinuousLinearEquiv.neg ℝ)
      have JJ(a b:SpaceTimeModel):chartB G z a b=graphMinkowskiPair (J a) (J b):=by
        change chartB G z a b=graphMinkowskiPair (-(I a)) (-(I b))
        rw [(c30rLead14_minkowski_sign_neg_read (I a) (I b)).2.2]
        exact eq a b
      have p:0<J n 0:=neg_pos.mpr neg.1
      have q:0<J W 0:=neg_pos.mpr good.2
      exact c30rLead14_actual_future_vertical_has_its_own_uniform_normal_pair_floor
        G z n W J JJ (fun a b=>c30rLead14_written_symm_of_same_matrix G z a b
          (fun i j=>(congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M i j) Sym).symm)) N p q
        1 zero_lt_one (by rw [Wn];norm_num)

/-- This is the true nonstationary regraph used in the normalized
positive Rindler and extreme angular rooms. Transported maximality
and the true normal are used directly; the original solver is not
asked for a second chart-adapted flux equation. -/
theorem c30rTod5_the_same_transported_maximal_normal_produces_the_actual_local_nonstationary_weighted_comparison_room_from_its_own_physical_positive_pressure
    (G:Cov2)(φ:SpaceTimeModel→ℝ)(U:Set SpaceModel)(W:Set SpaceTimeModel)
    (Uo:IsOpen U)(Wo:IsOpen W)(h:SpaceModel→ℝ)(ns:SpaceModel→SpaceTimeModel)
    (gC:∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) W)
    (gD:∀z∈W,IsUnit (G z).det)(gS:∀z∈W,(G z).transpose=G z)
    (gL:∀z∈W,∃ J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,chartB G z a b=graphMinkowskiPair (J a) (J b))
    (sc:ContDiffOn ℝ 3 φ W)(st:∀z∈W,0<graphActualClockSquare G φ z)
    (hS:ContDiffOn ℝ ∞ h U)(nsS:ContDiffOn ℝ ∞ ns U)
    (ab:MapsTo (actualGraphTiltedRepackImmersion h) U W)
    (a b C L:ℝ):
    let j:=actualGraphTiltedRepackImmersion h
    let v:=actualWrittenGraphAngle G j ns (graphActualTemporalObserver G φ∘j)
    (∀x∈U,chartB G (j x) (ns x) (ns x)= -1 ∧
      (∀r,chartB G (j x) (ns x) (fderiv ℝ j x r)=0) ∧
      actualGraphImmersionMaximalGauge G j ns x=0 ∧
      chartB G (j x) (eAxis 0) (eAxis 0)<0 ∧ chartB G (j x) (ns x) (eAxis 0)<0 ∧
      0<fderiv ℝ φ (j x) (eAxis 0))→
    ContinuousOn v U ∧ ∀x∈U,1≤v x ∧
      (C30RLead14OriginalWeightedReserve G φ (j x) a b C L→
        Nonempty (C30RLead14OriginalWeightChart (φ∘j) v x a b C L)):=by
  intro j v given
  let n:=stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h)∘j
  have js:ContDiffOn ℝ ∞ j U:=
    actualAxisRepack.symm.contDiff.contDiffOn.comp (hS.prodMk contDiffOn_id) (fun _ _=>mem_univ _)
  have nEq:EqOn n ns U:=by
    intro x hx
    have Lp:=given x hx
    have pos:0< -chartB G (j x) (ns x) (eAxis 0):=neg_pos.mpr Lp.2.2.2.2.1
    exact (c30rTod5_the_true_unit_normal_on_the_actual_regraph_determines_its_regular_pressure_and_normal_literally
      G h x ((hS.contDiffAt (Uo.mem_nhds hx)).differentiableAt (by simp)) (ns x)
      (gS _ (ab hx)) (gD _ (ab hx)) Lp.1 Lp.2.1 pos).2.1
  have nC:ContDiffOn ℝ ∞ n U:=nsS.congr nEq
  have nMax(x:SpaceModel)(hx:x∈U):actualGraphImmersionMaximalGauge G j n x=0:=by
    have eq:actualGraphImmersionNativeK G j n x=actualGraphImmersionNativeK G j ns x:=by
      ext i l
      unfold actualGraphImmersionNativeK actualGraphImmersionNativeKField
      rw [nEq hx]
    have old:actualGraphImmersionMaximalGauge G j ns x=0:=(given x hx).2.2.1
    unfold actualGraphImmersionMaximalGauge at ⊢ old
    rw [eq]
    exact old
  have nc₂:ContDiffOn ℝ ∞ (chartB G) W:=(c30rLead14_written_same_actual_LeviCivita_smooth G W Wo gC (fun x X=>(gD x X).ne_zero)).1
  have obs:=c30rLead14_actual_clock_observer_is_smooth_where_temporal G φ W Wo gC gD sc st
  have cont:ContinuousOn v U:=by
    change ContinuousOn (fun x=> -chartB G (j x) (ns x) (graphActualTemporalObserver G φ (j x))) U
    exact ((((nc₂.continuousOn.comp js.continuousOn ab).clm_apply nsS.continuousOn).clm_apply
      (obs.continuousOn.comp js.continuousOn ab))).neg
  refine ⟨cont,?_⟩
  intro x hx
  let m:=given x hx
  obtain ⟨J,jj⟩:=gL (j x) (ab hx)
  have q:1≤v x:=
    c30rTod5_the_true_regraph_normal_and_temporal_wall_observer_have_the_same_future_unit_angle_from_the_same_physical_time_leg
      G φ (j x) (ns x) (eAxis 0) (gD _ (ab hx)) (gS _ (ab hx)) (st _ (ab hx))
      m.1 m.2.2.2.1 m.2.2.2.2.1 m.2.2.2.2.2 J jj
  refine ⟨q,fun Q=>?_⟩
  exact c30rTod5_the_original_maximal_graph_pays_its_native_weight_chart_in_its_own_stationary_room (φ∘j) v x
    U Uo x hx id rfl continuousAt_id G W Wo gC gD gS gL φ sc st h hS ab a b C L nC
    (fun y Y=>⟨by
      change chartB G (j y) (n y) (n y)= -1
      rw [nEq Y]
      exact (given y Y).1,fun r=>by
        change chartB G (j y) (n y) (fderiv ℝ j y r)=0
        rw [nEq Y]
        exact (given y Y).2.1 r,nMax y Y⟩)
    (zero_lt_one.trans_le q) Q (fun _ _=>rfl)
    (fun y Y=>by
      change -chartB G (j y) (ns y) (graphActualTemporalObserver G φ (j y))=
        -chartB G (j y) (n y) (graphActualTemporalObserver G φ (j y))
      rw [nEq Y])

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_transported_maximal_normal_produces_the_actual_local_nonstationary_weighted_comparison_room_from_its_own_physical_positive_pressure
