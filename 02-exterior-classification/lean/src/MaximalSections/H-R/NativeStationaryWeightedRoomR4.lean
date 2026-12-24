import C30RLead14CompactWeightedR2
import C30RTod5GermLocalMetricConnectionR2
import C30RLead14MaximalActualWeakR3
import TOD4_GRAPH_ACTUAL_WRITTEN_INDUCED_METRIC_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem c30rTod5_written_actual_lorentz_frame_has_no_radical
    (G : Cov2) (z : SpaceTimeModel) (A : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (eq : ∀ u v,chartB G z u v=graphMinkowskiPair (A u) (A v))
    (v : SpaceTimeModel) (h : ∀ w,chartB G z w v=0) :
    v=0 := by
  let w : SpaceTimeModel := WithLp.toLp 2 (fun i : Ix4 => if i=0 then -(A v i) else A v i)
  have k := h (A.symm w)
  rw [eq,A.apply_symm_apply] at k
  have at0 : w 0= -(A v 0) := by
    change (if (0 : Ix4)=0 then -(A v 0) else A v 0)=_
    simp
  have ats (i : Ix3) : w i.succ=A v i.succ := by
    change (if i.succ=0 then -(A v i.succ) else A v i.succ)=_
    simp [Fin.succ_ne_zero]
  have s : (A v 0)^2+(∑ i : Ix3,(A v i.succ)^2)=0 := by
    unfold graphMinkowskiPair at k
    rw [at0] at k
    simp_rw [ats] at k
    simpa only [neg_mul,neg_neg,pow_two] using k
  have p (i : Ix3) : (A v i.succ)^2=0 := by
    have b := Finset.single_le_sum (fun j (_ : j∈(Finset.univ : Finset Ix3)) =>
      sq_nonneg (A v j.succ)) (Finset.mem_univ i)
    have S := Finset.sum_nonneg (fun j (_ : j∈(Finset.univ : Finset Ix3)) =>
      sq_nonneg (A v j.succ))
    nlinarith only [s,b,S,sq_nonneg (A v 0),sq_nonneg (A v i.succ)]
  have p₀ : (A v 0)^2=0 := by
    have S := Finset.sum_nonneg (fun j (_ : j∈(Finset.univ : Finset Ix3)) =>
      sq_nonneg (A v j.succ))
    nlinarith only [s,S,sq_nonneg (A v 0)]
  apply A.injective
  rw [map_zero]
  ext i
  refine Fin.cases ?_ (fun k=>?_) i
  · change A v 0=0
    exact (pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp p₀
  · change A v k.succ=0
    exact (pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp (p k)

set_option maxHeartbeats 0 in
/-- The actual stationary graph is its own physical weighted room. The
intrinsic metric, its nonsingularity, both ambient connection slots
and the maximally curved shape are read on the same immersion. In
particular the compact weighted estimate needs no separate normal
coordinate chart or independently supplied three-metric. -/
theorem c30rTod5_the_original_maximal_graph_pays_its_native_weight_chart_in_its_own_stationary_room
    {Y : Type*} [TopologicalSpace Y] (sig v : Y→ℝ) (p : Y)
    (U : Set SpaceModel) (Uo : IsOpen U) (x : SpaceModel) (X : x∈U)
    (read : SpaceModel→Y) (center : read x=p) (readC : ContinuousAt read x)
    (G : Cov2) (W : Set SpaceTimeModel) (Wo : IsOpen W)
    (gC : ∀ i k,ContDiffOn ℝ ∞ (fun z=>G z i k) W)
    (gD : ∀ z∈W,IsUnit (G z).det) (gS : ∀ z∈W,(G z).transpose=G z)
    (gL : ∀ z∈W,∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,chartB G z a b=graphMinkowskiPair (J a) (J b))
    (σ : SpaceTimeModel→ℝ) (sc : ContDiffOn ℝ 3 σ W)
    (st : ∀ z∈W,0<graphActualClockSquare G σ z)
    (u : SpaceModel→ℝ) (uC : ContDiffOn ℝ ∞ u U)
    (jW : MapsTo (actualGraphTiltedRepackImmersion u) U W)
    (a b C L : ℝ) :
    let j := actualGraphTiltedRepackImmersion u
    let n := stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope u)∘j
    ContDiffOn ℝ ∞ n U →
    (∀ y∈U,chartB G (j y) (n y) (n y)= -1 ∧
      (∀ r,chartB G (j y) (n y) (fderiv ℝ j y r)=0) ∧
      actualGraphImmersionMaximalGauge G j n y=0) →
    0<v p → C30RLead14OriginalWeightedReserve G σ (j x) a b C L →
    EqOn (sig∘read) (σ∘j) U →
    EqOn (v∘read) (actualWrittenGraphAngle G j n ((graphActualTemporalObserver G σ)∘j)) U →
    Nonempty (C30RLead14OriginalWeightChart sig v p a b C L) := by
  intro j n nC geometry vp reserve clock angle
  have gc (z : SpaceTimeModel) (Z : z∈W) : (G z).det≠0 := (gD z Z).ne_zero
  obtain ⟨reg,_,conn⟩ := c30rTod5_the_real_written_LeviCivita_and_spray_need_only_the_native_open_symmetric_metric G W Wo gC gc gS
  have opt := c30rLead14_written_same_actual_LeviCivita_smooth G W Wo gC gc
  have jc : ContDiffOn ℝ ∞ j U :=
    (actualAxisRepack.symm.contDiff.contDiffOn (s:=Set.univ)).comp
      (uC.prodMk contDiff_id.contDiffOn) (fun _ _=>mem_univ _)
  have pp (y : SpaceModel) (Y : y∈U) (r : SpaceModel) (r0 : r≠0) :
      0<endMatrixPair (actualGraphImmersionNativeH G j y) r r := by
    obtain ⟨frame,fr⟩ := gL (j y) (jW Y)
    obtain ⟨nU,nO,_⟩ := geometry y Y
    exact actualStationaryGraph_written_metric_positive_of_same_normal G u y
      ((uC.contDiffAt (Uo.mem_nhds Y)).differentiableAt (by simp)) frame fr (n y) nU nO r r0
  have pX (r : Tangent) (r0 : r≠0) :
      0<spinPhysicalQuadratic (actualGraphImmersionNativeH G j x) r := by
    let rr : SpaceModel := WithLp.toLp 2 r
    have rr0 : rr≠0 := by
      intro e
      apply r0
      funext i
      exact congrArg (fun y : SpaceModel=>y i) e
    exact pp x X rr rr0
  have gT (y : SpaceModel) (Y : y∈U) :
      ∀ d : SpaceTimeModel, (∀ w : SpaceTimeModel, chartB G (j y) w d = 0) → (d = 0) := by
    obtain ⟨J,H⟩ := gL (j y) (jW Y)
    exact c30rTod5_written_actual_lorentz_frame_has_no_radical G (j y) J H
  obtain ⟨frame,fr⟩ := gL (j x) (jW X)
  have ff : 0< -chartB G (j x) (n x) (graphActualTemporalObserver G σ (j x)) := by
    have e := angle X
    change v (read x)= -chartB G (j x) (n x) (graphActualTemporalObserver G σ (j x)) at e
    rw [center] at e
    rwa [←e]
  exact ⟨{
    U := U, Uo := Uo, x := x, xU := X, chart := read, atPoint := center, continuous := readC,
    G := G, σ := σ, j := j, n := n, W := W, Wo := Wo, jW := jW,
    smoothG := gC, smoothBil := opt.1, nondet := gD, smoothClock := sc, isTemporal := st,
    jSmooth := jc, nSmooth := nC, hPositive := pX,
    hNondet := fun y Y=>actualGraph_a_true_strict_positive_spatial_quadratic_form_has_its_own_nonsingular_matrix
      (actualGraphImmersionNativeH G j y) (pp y Y),
    metricNear := (Wo.eventually_mem (jW X)).mono (fun z Z=>conn z Z),
    geom := fun y Y=>⟨(reg (j y) (jW Y)).1,conn (j y) (jW Y),gT y Y,
      (geometry y Y).2.1,(geometry y Y).1,(geometry y Y).2.2⟩,
    frame := frame, lorentz := fr, symm := gS (j x) (jW X), future := ff, reserve := reserve,
    clock := clock, angle := angle }⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_original_maximal_graph_pays_its_native_weight_chart_in_its_own_stationary_room
