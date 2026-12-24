import C30RTod5TheTruePositiveRadialAndAngularComparisonBoxUsesOnlyTheSameOldHeightOnItsCompactPhysicalDomainR4
import C30RTod5TheTransportedPhysicalNormalOfTheActualNonstationaryRegraphProducesItsOwnWeightedComparisonChartAndFutureAngleR2
import C30RTod5TheActualIndependentRindlerWallsHaveTheirLiteralPhysicalComparisonClockCovectorsOnTheWholeGenuineOpenPositiveRatioRoom
import C30RTod5TheGenuineNondegenerateReferenceCapPaysOneCompleteIndependentAngularAndRadialWeightedAngleRoomOnAllItsTrueSmallScales

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

private theorem sameActualWeightChartOnSmallerPhysicalLabelRoom
    {Y:Type*}[TopologicalSpace Y]
    (f v f' v':Y→ℝ)(p:Y)(a b C L:ℝ)(W:Set Y)(Wo:IsOpen W)(pW:p∈W)
    (eqf:EqOn f' f W)(eqv:EqOn v' v W)
    (R:C30RLead14OriginalWeightChart f v p a b C L):
    Nonempty (C30RLead14OriginalWeightChart f' v' p a b C L):=by
  have N:∀ᶠ x in 𝓝 R.x,R.chart x∈W:=R.continuous.tendsto.eventually
    (Wo.mem_nhds (by rw [R.atPoint];exact pW))
  obtain ⟨U,sub,Uo,xU⟩:=mem_nhds_iff.mp ((R.Uo.eventually_mem R.xU).and N)
  have inc:U⊆R.U:=fun x h=>(sub h).1
  exact ⟨{
    U := U
    Uo := Uo
    x := R.x
    xU := xU
    chart := R.chart
    atPoint := R.atPoint
    continuous := R.continuous
    G := R.G
    σ := R.σ
    j := R.j
    n := R.n
    W := R.W
    Wo := R.Wo
    jW := fun x h=>R.jW (inc h)
    smoothG := R.smoothG
    smoothBil := R.smoothBil
    nondet := R.nondet
    smoothClock := R.smoothClock
    isTemporal := R.isTemporal
    jSmooth := R.jSmooth.mono inc
    nSmooth := R.nSmooth.mono inc
    hPositive := R.hPositive
    hNondet := fun x h=>R.hNondet x (inc h)
    metricNear := R.metricNear
    geom := fun x h=>R.geom x (inc h)
    frame := R.frame
    lorentz := R.lorentz
    symm := R.symm
    future := R.future
    reserve := R.reserve
    clock := fun x h=>(eqf (sub h).2).trans (R.clock (inc h))
    angle := fun x h=>(eqv (sub h).2).trans (R.angle (inc h))
  }⟩

/-- All weights and angle observations are those of the actual local
four-metric and the same transported maximal graph. At the central
logarithmic radius and two central angles the three wall slopes
vanish, so the output is its true time angle. -/
theorem c30rTod5_the_actual_nondegenerate_rectangular_maximal_graph_pays_its_true_central_time_angle_without_a_boundary_slope
    (B cr ca a b C L:ℝ)(B0:0≤B)(crp:0<cr)(cap:0<ca)
    (a0:0≤a)(b0:0≤b)(C0:0≤C)(L0:0<L):
    let R:=1+(2*B+2)/cr
    let A:=1+(2*B+2)/ca
    let ℓ:=c30rTod5FiniteComparisonLog R
    let K:={x:SpaceModel| |ℓ x|≤R ∧ |x 1|≤A ∧ |x 2|≤A}
    let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
    ∃ M≥1,∀(G:Cov2)(U:Set SpaceModel)(W:Set SpaceTimeModel)(h:SpaceModel→ℝ)(n:SpaceModel→SpaceTimeModel),
      let j:=actualGraphTiltedRepackImmersion h
      IsOpen U → IsOpen W → K⊆U →
      (∀z∈W,0<axisRead 1 z) →
      (∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) W) →
      (∀z∈W,IsUnit (G z).det) →
      (∀z∈W,(G z).transpose=G z) →
      (∀z∈W,∃ I:SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀u v,chartB G z u v=graphMinkowskiPair (I u) (I v)) →
      (∀z∈W,0<graphActualClockSquare G φ z) →
      ContDiffOn ℝ ∞ h U → ContDiffOn ℝ ∞ n U → MapsTo j U W →
      (∀x∈K,|h x|≤B) →
      (∀x∈U,chartB G (j x) (n x) (n x)= -1 ∧
        (∀r,chartB G (j x) (n x) (fderiv ℝ j x r)=0) ∧
        actualGraphImmersionMaximalGauge G j n x=0 ∧
        chartB G (j x) (eAxis 0) (eAxis 0)<0 ∧ chartB G (j x) (n x) (eAxis 0)<0) →
      (∀z∈c30rTod5ClosedRectangularPhysicalComparisonBox B R A,C30RLead14OriginalWeightedReserve G φ z a b C L) →
      ∀x:SpaceModel,x 0=1→x 1=0→x 2=0→
        -chartB G (j x) (n x) (graphActualTemporalObserver G (axisRead 0) (j x))≤M:=by
  intro R A ℓ K φ
  have Rp:0<R:=add_pos zero_lt_one (div_pos (by linarith only [B0]) crp)
  have Ap:0<A:=add_pos zero_lt_one (div_pos (by linarith only [B0]) cap)
  obtain ⟨P,Kc,ℓC,PC,PK,fix,box,ℓread,extension⟩:=
    c30rTod5_the_same_smooth_local_maximal_graph_needs_no_height_and_angle_extension_inside_its_actual_positive_ray_box R A Rp Ap
  obtain ⟨M,M1,wm⟩:=
    c30rTod5_the_true_radial_and_both_angular_walls_pay_uniform_interior_measured_angle_on_the_actual_maximal_graph_without_any_boundary_angle
      B cr ca a b C L B0 crp cap a0 b0 C0 L0
  refine ⟨M,M1,?_⟩
  intro G U W h n j Uo Wo KU rad gC gD gS lor clock hs ns jW height actual reserve x x0 x1 x2
  have data(z:SpaceTimeModel)(hz:0<axisRead 1 z):=
    c30rTod5_the_true_physical_rectangular_wall_has_its_exact_log_radial_and_two_angular_covector_components B cr ca B0 crp cap z hz
  have φC : ContDiffOn ℝ 3 φ W:=
    (((data (eAxis 1) (by simp [axisRead,eAxis])).1).mono rad).of_le (by simp)
  have co(x:SpaceModel)(hx:x∈U):0<fderiv ℝ φ (j x) (eAxis 0):=by
    rw [(data (j x) (rad _ (jW hx))).2.2.2.2.2.1 (eAxis 0)
      (by simp [axisRead,eAxis]) (by simp [axisRead,eAxis]) (by simp [axisRead,eAxis]) (by simp [axisRead,eAxis])]
    exact zero_lt_one
  let v:=actualWrittenGraphAngle G j n (graphActualTemporalObserver G φ∘j)
  obtain ⟨vc,good⟩:=
    c30rTod5_the_same_transported_maximal_normal_produces_the_actual_local_nonstationary_weighted_comparison_room_from_its_own_physical_positive_pressure
      G φ U W Uo Wo h n gC gD gS lor φC clock hs ns jW a b C L
      (fun q hq=>⟨(actual q hq).1,(actual q hq).2.1,(actual q hq).2.2.1,
        (actual q hq).2.2.2.1,(actual q hq).2.2.2.2,co q hq⟩)
  obtain ⟨ch,cv,eh,ev⟩:=extension h v (hs.continuousOn.mono KU) (vc.mono KU)
  let h' := h∘P
  let v' := v∘P
  let w := fun q:SpaceModel=>h' q+B+1-c30rTod5CenteredRealFixedLogOrAngleWall cr (ℓ q)-
    c30rTod5CenteredRealFixedLogOrAngleWall ca (q 1)-c30rTod5CenteredRealFixedLogOrAngleWall ca (q 2)
  have wRead:EqOn w (φ∘j) K:=by
    intro q hq
    change (h∘P) q+B+1-c30rTod5CenteredRealFixedLogOrAngleWall cr (ℓ q)-
      c30rTod5CenteredRealFixedLogOrAngleWall ca (q 1)-c30rTod5CenteredRealFixedLogOrAngleWall ca (q 2)=
      h q+(B+1)-c30rTod5CenteredRealFixedLogOrAngleWall cr (Real.log (q 0))-
      c30rTod5CenteredRealFixedLogOrAngleWall ca (q 1)-c30rTod5CenteredRealFixedLogOrAngleWall ca (q 2)
    rw [eh hq,show ℓ q=Real.log (q 0) from ℓread q hq]
    ring
  have boxj(q:SpaceModel)(hq:q∈K):j q∈c30rTod5ClosedRectangularPhysicalComparisonBox B R A:=by
    exact ⟨abs_le.mp (height q hq), (box q).mp hq⟩
  have lift(q:SpaceModel)(hq:q∈interior K)(_ :0<w q):Nonempty (C30RLead14OriginalWeightChart w v' q a b C L):=by
    have p: q∈K:=interior_subset hq
    obtain ⟨Z⟩:=(good q (KU p)).2 (reserve _ (boxj q p))
    exact sameActualWeightChartOnSmallerPhysicalLabelRoom (φ∘j) v w v' q a b C L (interior K) isOpen_interior hq
      (wRead.mono interior_subset) (ev.mono interior_subset) Z
  have lx:ℓ x=0:=by
    change Real.log (max (Real.exp (-R-1)) (x 0))=0
    have e:Real.exp (-R-1)≤(1:ℝ):=calc
      _≤Real.exp 0:=Real.exp_le_exp.mpr (by linarith only [Rp])
      _=1:=Real.exp_zero
    rw [x0,max_eq_right e,Real.log_one]
  have xK:x∈K:=by
    change |ℓ x|≤R ∧ |x 1|≤A ∧ |x 2|≤A
    rw [lx,x1,x2,abs_zero]
    exact ⟨Rp.le,Ap.le,Ap.le⟩
  have vpos(q:SpaceModel):1≤v' q:=(good (P q) (KU (PK q))).1
  have q₀: v' x≤M:=
    wm h' v' ℓ (fun z:SpaceModel=>z 1) (fun z:SpaceModel=>z 2) ch ℓC
      (show SpaceModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) 1).continuous (show SpaceModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) 2).continuous
      Kc cv.continuousOn vpos (fun q hq=>by change |(h∘P) q|≤B;rw [eh hq];exact height q hq)
      lift x xK lx x1 x2
  have dφ : fderiv ℝ φ (j x)=axisRead 0:=
    (data (j x) (rad _ (jW (KU xK)))).2.2.2.2.2.2 x0 x1 x2
  have cov:graphActualClockCovector φ (j x)=graphActualClockCovector (axisRead 0) (j x):=by
    funext i
    change fderiv ℝ φ (j x) (eAxis i)=fderiv ℝ (axisRead 0) (j x) (eAxis i)
    rw [dφ,(axisRead 0).fderiv]
  have obs:graphActualTemporalObserver G φ (j x)=graphActualTemporalObserver G (axisRead 0) (j x):=by
    unfold graphActualTemporalObserver graphActualClockSquare graphActualClockGradient
    rw [cov]
  change -chartB G (j x) (n x) (graphActualTemporalObserver G (axisRead 0) (j x))≤M
  have actualV:v x≤M:=(ev xK) ▸ q₀
  change -chartB G (j x) (n x) (graphActualTemporalObserver G φ (j x))≤M at actualV
  simpa only [obs] using actualV

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_nondegenerate_rectangular_maximal_graph_pays_its_true_central_time_angle_without_a_boundary_slope
