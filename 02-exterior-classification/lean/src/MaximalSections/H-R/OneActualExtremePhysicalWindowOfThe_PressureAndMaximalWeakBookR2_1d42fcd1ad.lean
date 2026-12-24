import C30RTod5TheSameTrueFixedAlphaExtremeSpacetimeWriterPaysTheActualOldMaximalGaugeAndWholeNonstationaryWeakEquationOnItsOwnOriginalOpenRoomR2
import C30RTod5TheGenuineSmallExtremeMaximalGraphsHaveOneOriginalTimeAngleAtEveryTrueInteriorCenterWithoutRewritingAnyTheirEventsR3
import C30RTod5TheSameActualExtremeOriginalTimeAnglePaysOneTrueLipschitzSlopeAndPressureFloorForAllMeasuredFixedAlphaGraphJetsR2
import C30RTod5OneGenuineOpenFixedAlphaExtremeRoomContainsAConvexPhysicalReserveAndAllTheLateSmallOldRoofsOnOneWholeComparisonBall

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix ContinuousLinearMap Metric TopologicalSpace C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

private theorem tod5_true_four_spatial_cube_smallness_stays_strictly_inside_its_actual_old_ball
    (p y x:V)(d:ℝ)(dp:0<d)(h:y∈ball p (d/2))
    (r:∀i:Ix3,|x i-y i|≤d/8):x∈ball p d:=by
  have b:‖x-y‖≤3*(d/8):=by
    rw [PiLp.norm_eq_of_L2]
    have q:∑i:Ix3,‖(x-y) i‖^2≤(3*(d/8))^2:=by
      calc
        _≤∑_:Ix3,(d/8)^2:=Finset.sum_le_sum (fun i _=>by
          change ‖x i-y i‖^2≤(d/8)^2
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (r i) _)
        _≤_:=by
          norm_num [Ix3,Finset.sum_const,nsmul_eq_mul]
          nlinarith only [sq_nonneg (d/8)]
    exact (Real.sqrt_le_sqrt q).trans_eq (Real.sqrt_sq (by positivity))
  have t:=dist_triangle x y p
  rw [dist_eq_norm x y] at t
  rw [mem_ball]
  linarith only [t,b,mem_ball.mp h,dp]

/-- The actual small fixed-alpha old graph, on one genuine original
spacetime room, satisfies its complete nonstationary weak equation
and pays the same positive pressure and genuine first-slope
bounds in a fixed interior ball on every sufficiently late scale.
No normal, boundary slope, pressure bound, or local solution is
given independently of the one globally solved old section. -/
theorem c30rTod5_the_same_old_maximal_graph_and_its_real_small_extreme_roof_pay_all_local_nonautonomous_equation_inputs_after_one_fixed_buffer_choice
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (u:Q→ℝ)(X:ℝ→E→M)(r₀:H.actualOutsideOpen)(h:ℝ→V→ℝ)
    (U₀:Set V)(Uo:IsOpen U₀)(p:V)(hp:p∈U₀)(W:Set E)(Wo:IsOpen W)
    (pW:actualAxisRepack.symm (0,p)∈W)(η b l B bI:ℝ)
    (ηp:0<η)(bp:0<b)(lp:0<l)(B0:0≤B)(bI0:0≤bI):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let j:=fun ε=>actualGraphTiltedRepackImmersion (h ε)
    let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) H.g
    ContMDiff CutModel RModel ∞ u→
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H u q))→
    (∀ε∈Ioo (0:ℝ) η,ContMDiffOn NativeSpaceTimeModel STModel ∞ (X ε) W ∧ MapsTo (X ε) W H.outside)→
    (∀ε∈Ioo (0:ℝ) η,ContDiffOn ℝ ∞ (h ε) U₀ ∧
      ∀x∈U₀,j ε x∈W→∃q:Q,X ε (j ε x)=(N.product (u q,q)).val)→
    (∀ε∈Ioo (0:ℝ) η,∀i j,ContDiffOn ℝ ∞ (fun z=>G ε z i j) W)→
    (∀ε∈Ioo (0:ℝ) η,∀z∈W,(G ε z).det<0 ∧ (G ε z).transpose=G ε z ∧
      (∃L:E≃L[ℝ]E,∀v w,chartB (G ε) z v w=graphMinkowskiPair (L v) (L w)) ∧
      b^2≤ -G ε z 0 0 ∧ l≤graphActualClockSquare (G ε) (axisRead 0) z ∧
      graphMatrixPrice (G ε z)⁻¹ bI)→
    (∀ε∈Ioo (0:ℝ) η,∀i j,∀n:ℕ,n≤2→∀z∈W,
      ‖iteratedFDeriv ℝ n (fun w=>G ε w i j) z‖≤B)→
    (∀a>0,∃ηₐ>0,∀ε∈Ioo (0:ℝ) ηₐ,∀x∈U₀,|h ε x|≤a)→
    ∃K:Set E,IsCompact K ∧ Convex ℝ K ∧ K⊆W ∧ ∃d>0,∃θ>0,θ≤η ∧ ∃R≥0,∃m>0,
      ∀ε∈Ioo (0:ℝ) θ,ContDiffOn ℝ ∞ (h ε) (ball p d) ∧
      (∀x∈ball p d,let q:=actualGraphFullJetDisplay (h ε) x;
        j ε x∈K ∧ ‖fderiv ℝ (h ε) x‖≤R ∧ ‖q.2.2‖≤R ∧ m≤actualGraphNativeFullJetPressure (G ε) q) ∧
      (∀φ:V→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆ball p d→
        (∫x,stationaryGraphWeakIntegrand
          (fun y i=>actualGraphVerticalFrozenJetFlux (G ε) i.succ (actualGraphFullJetDisplay (h ε) y))
          (actualGraphVerticalOriginalLowerSource (G ε)∘actualGraphFullJetDisplay (h ε)) φ x)=0):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro j G us old xS hr gS amb bounds small
  obtain ⟨K,Kc,Kv,KW,d,dp,Bh,Bhp,D0,geom,cube⟩:=
    c30rTod5_one_true_fixed_alpha_spacetime_room_contains_a_convex_buffer_for_whole_small_event_roofs_and_their_real_spatial_comparison_cubes
      W Wo U₀ Uo p hp pW
  obtain ⟨η₀,η₀p,sh⟩:=small Bh Bhp
  let θ₀:=min η η₀
  have θ₀p:0<θ₀:=lt_min ηp η₀p
  let F:=Ioo (0:ℝ) θ₀
  let U:=ball p d
  let S₀:=ball p (d/2)
  let n:=fun ε x=>stationaryGraphNormalCoord (G ε) (actualGraphVerticalPhysicalSlope (h ε)) (j ε x)
  let D:Opens V:=⟨U,isOpen_ball⟩
  let O:Opens E:=⟨W,Wo⟩
  have aη {ε:ℝ}(eF:ε∈F):ε∈Ioo (0:ℝ) η:=⟨eF.1,eF.2.trans_le (min_le_left _ _)⟩
  have Kmap(ε:ℝ)(eF:ε∈F):MapsTo (j ε) U K:=by
    intro x xu
    have xc: x∈closedBall p d:=ball_subset_closedBall xu
    exact geom (h ε) x xc (sh ε ⟨eF.1,eF.2.trans_le (min_le_right _ _)⟩ x (D0 xc))
  have hs(ε:ℝ)(eF:ε∈F):ContDiffOn ℝ ∞ (h ε) U:=(hr ε (aη eF)).1.mono (ball_subset_closedBall.trans D0)
  have sp(ε:ℝ)(eF:ε∈F)(z:E)(w:z∈W):chartB (G ε) z (eAxis 0) (eAxis 0)<0:=by
    rw [chartB_axes]
    have a:0<b^2:=sq_pos_of_pos bp
    have s: b^2≤ -G ε z 0 0:=(amb ε (aη eF) z w).2.2.2.1
    linarith only [a,s]
  have law(ε:ℝ)(eF:ε∈F):=c30rTod5_the_same_actual_physical_extreme_open_graph_reads_its_original_maximal_gauge_and_weak_equation_without_a_second_local_solution
    N Qe u (X ε) r₀ (h ε) D O us old (xS ε (aη eF)).1 (xS ε (aη eF)).2
    (hs ε eF) (fun x hx=>KW (Kmap ε eF hx))
    (fun x hx=>(hr ε (aη eF)).2 x (D0 (ball_subset_closedBall hx)) (KW (Kmap ε eF hx)))
    (gS ε (aη eF)) (fun z hz=>(amb ε (aη eF) z hz).1)
    (fun z hz=>(amb ε (aη eF) z hz).2.1) (fun z hz=>(amb ε (aη eF) z hz).2.2.1)
    (fun x hx=>sp ε eF _ (KW (Kmap ε eF hx)))
  obtain ⟨a,ap,M,M1,angle⟩:=
    c30rTod5_the_actual_small_extreme_old_graphs_pay_their_same_time_angle_uniformly_at_every_real_comparison_center
      F G U W K S₀ isOpen_ball Wo KW (d/8) B bI l (by positivity) B0 bI0 lp
      (fun ε eF=>gS ε (aη eF))
      (fun ε eF z hz=>⟨isUnit_iff_ne_zero.mpr (amb ε (aη eF) z hz).1.ne,
        (amb ε (aη eF) z hz).2.1,(amb ε (aη eF) z hz).2.2.1⟩)
      (fun ε eF i j n hn z hz=>bounds ε (aη eF) i j n hn z (KW hz))
      (fun ε eF z hz=>(amb ε (aη eF) z (KW hz)).2.2.2.2.2)
      (fun ε eF z hz=>(amb ε (aη eF) z (KW hz)).2.2.2.2.1) h n hs
      (fun ε eF=>(law ε eF).1) (fun ε eF x hx=>KW (Kmap ε eF hx))
      (fun ε eF x hx=>((law ε eF).2.1 x hx).2)
      (fun ε eF y Y x hx=>by
        have w:=tod5_true_four_spatial_cube_smallness_stays_strictly_inside_its_actual_old_ball p y x d dp Y hx
        exact ⟨w,Kmap ε eF w⟩)
  obtain ⟨R,R0,m,mp,ests⟩:=
    c30rTod5_one_uniform_actual_original_time_angle_and_clock_square_pay_the_real_old_roofs_full_slope_and_positive_conormal_pressure
      M B l b M1 B0 lp bp
  obtain ⟨ηa,ηap,as⟩:=small (a/4) (by positivity)
  let θ:=min θ₀ ηa
  have θp:0<θ:=lt_min θ₀p ηap
  refine ⟨K,Kc,Kv,KW,d/2,half_pos dp,θ,θp,(min_le_left _ _).trans (min_le_left _ _),R,R0,m,mp,?_⟩
  intro ε Eε
  have eF:ε∈F:=⟨Eε.1,Eε.2.trans_le (min_le_left _ _)⟩
  have su:S₀⊆U:=ball_subset_ball (half_lt_self dp).le
  refine ⟨(hs ε eF).mono su,?_,?_⟩
  · intro x hx
    let z:=j ε x
    have hk:z∈K:=Kmap ε eF (su hx)
    have w:=amb ε (aη eF) z (KW hk)
    have a:=angle ε eF x hx (fun y Y=>
      as ε ⟨Eε.1,Eε.2.trans_le (min_le_right _ _)⟩ y
        (D0 (ball_subset_closedBall (tod5_true_four_spatial_cube_smallness_stays_strictly_inside_its_actual_old_ball p x y d dp hx Y))))
    have r:=((law ε eF).2.1 x (su hx)).2
    have entry(i j:Ix4):|G ε z i j|≤B:=by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
        (bounds ε (aη eF) i j 0 (by norm_num) z (KW hk))
    refine ⟨hk,ests (G ε) (h ε) x (n ε x)
      (((hs ε eF).contDiffAt (isOpen_ball.mem_nhds (su hx))).differentiableAt (by simp))
      w.2.1 (isUnit_iff_ne_zero.mpr w.1.ne) w.2.2.1 w.2.2.2.2.1 w.2.2.2.1
      entry r.1 r.2.2.2.2 r.2.1 a⟩
  · intro φ φS φC φU
    exact (law ε eF).2.2 φ φS φC (φU.trans su)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_old_maximal_graph_and_its_real_small_extreme_roof_pay_all_local_nonautonomous_equation_inputs_after_one_fixed_buffer_choice
