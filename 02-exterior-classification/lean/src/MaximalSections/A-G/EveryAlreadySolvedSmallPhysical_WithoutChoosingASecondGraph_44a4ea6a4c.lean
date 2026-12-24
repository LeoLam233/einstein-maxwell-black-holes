import C30RTod5OneActualExtremePhysicalWindowOfTheOldGraphAutomaticallyPaysTheWholeUniformLocalSlopePressureAndMaximalWeakBookR2
import C30RTod5TheUnchangedPhysicalExtremeMaximalRoofsOwnTheSameLocalFirstHolderJetDirectlyFromTheirActualWeakEquationAndPressure
import C30RTod5UniformFirstHolderRowsChooseTheTrueSmallHeightThresholdBeforeAnyLatePhysicalExtremeRoofOrParameterIsChosen
import C30RTod5TheSameActualSpacetimeComponentTwoJetsControlBothWholeMatrixDerivativeOperatorsForItsRealNonstationaryHeightSourceR3
import C30RTod5TheActualOldExtremeKillingLapseDecaysWithItsOwnSmallTimeLegAndTheThreeMeasuredFirstHeightColumnsR2
import C30RTod5TheSameNonstationaryTiltedPhysicalGraphNormalIsSmoothOnItsTruePositivePressureRoomR2
import C30RTod6TheMeasuredGeometricMaximalGaugeOfEveryActualPositiveFiniteFillingPaysAllTestsOnItsOwnUnmodifiedAnnulusWithTheExactTimeSource
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix ContinuousLinearMap Metric TopologicalSpace C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

open C30RSeatEnds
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


set_option maxHeartbeats 0 in
/-- All admitted already solved roofs are measured on the same true
open physical room, even when their parameter and scale repeat and
several admitted late fills use that scale. From their own maximal
gauge one obtains the genuine inhomogeneous weak law, a uniformly
positive pressure, three small physical slopes and small old Killing
pairing before selecting a particular late root. -/
theorem c30rTod5_the_same_physical_extreme_roofs_of_all_admitted_sharp_solutions_pay_their_small_time_leg_and_three_small_slopes_and_killing_lapse_uniformly
 {I:Type*}(ε:I→ℝ)(G:I→Cov2)(h:I→V→ℝ)(T:I→E→E)
 (U₀:Set V)(Uo:IsOpen U₀)(p:V)(hp:p∈U₀)(W:Set E)(Wo:IsOpen W)
 (pW:actualAxisRepack.symm (0,p)∈W)(B bI b l B₀:ℝ)
 (B0:0≤B)(bI0:0≤bI)(bp:0<b)(lp:0<l)(B₀₀:0≤B₀)
 (ν:ℝ)(νp:0<ν):
 let j:=fun e=>actualGraphTiltedRepackImmersion (h e)
 let P:=fun e=>actualGraphVerticalPhysicalSlope (h e)
 let n:=fun e x=>stationaryGraphNormalCoord (G e) (P e) (j e x)
 (∀e:I,0<ε e)→
 (∀e:I,ContDiffOn ℝ ∞ (h e) U₀)→
 (∀e:I,∀i j,ContDiffOn ℝ ∞ (fun z=>G e z i j) W)→
 (∀e:I,∀z∈W,(G e z).det≤ -ν ∧ (G e z).transpose=G e z ∧
      (∃L:E≃L[ℝ]E,∀v w,chartB (G e) z v w=graphMinkowskiPair (L v) (L w)) ∧
      b^2≤ -G e z 0 0 ∧ l≤graphActualClockSquare (G e) (axisRead 0) z ∧
      graphMatrixPrice (G e z)⁻¹ bI ∧ ‖(G e z)⁻¹‖≤bI)→
 (∀e:I,∀i j,∀n:ℕ,n≤2→∀z∈W,‖iteratedFDeriv ℝ n (fun w=>G e w i j) z‖≤B)→
 (∀e:I,∀x∈U₀,j e x∈W→
    0<stationaryGraphPressure (G e) (P e) (j e x) ∧
    chartB (G e) (j e x) (n e x) (n e x)= -1 ∧
    (∀w,chartB (G e) (j e x) (n e x) (fderiv ℝ (j e) x w)=0) ∧
    actualGraphImmersionMaximalGauge (G e) (j e) (n e) x=0 ∧
    chartB (G e) (j e x) (n e x) (eAxis 0)<0)→
 (∀e:I,∀z∈W,|T e z 0|≤ε e ∧ ‖T e z‖≤B₀)→
 (∀a>0,∃η>0,∀e:I,ε e<η→∀x∈U₀,|h e x|≤a)→
 ∃r>0,ball p r⊆U₀ ∧
 ∃m>0,∀a>0,∃η>0,∀e:I,ε e<η→∀x∈ball p r,
    j e x∈W ∧ m≤actualGraphNativeFullJetPressure (G e) (actualGraphFullJetDisplay (h e) x) ∧
    (∀i:Ix3,|fderiv ℝ (h e) x (endUnitAxis i)|≤a) ∧
    |chartB (G e) (j e x) (n e x) (T e (j e x))|<a:=by
  intro j P n ep hs gs amb bounds geo Tprice small
  obtain ⟨K,Kc,Kv,KW,d,dp,Bh,Bhp,D0,geom,cube⟩:=
    c30rTod5_one_true_fixed_alpha_spacetime_room_contains_a_convex_buffer_for_whole_small_event_roofs_and_their_real_spatial_comparison_cubes W Wo U₀ Uo p hp pW
  obtain ⟨η₀,η₀p,h₀⟩:=small Bh Bhp
  let U:=ball p d
  let S₀:=ball p (d/2)
  let F:Set I:={e|ε e<η₀}
  have Us:U⊆U₀:=ball_subset_closedBall.trans D0
  have Ssub:S₀⊆U:=ball_subset_ball (half_lt_self dp).le
  have into(e:I)(he:e∈F):MapsTo (j e) U K:=fun x hx=>
    geom (h e) x (ball_subset_closedBall hx) (h₀ e he x (Us hx))
  have neg(e:I)(z:E)(hz:z∈W):(G e z).det<0:=(amb e z hz).1.trans_lt (neg_lt_zero.mpr νp)
  have vert(e:I)(z:E)(hz:z∈W):chartB (G e) z (eAxis 0) (eAxis 0)<0:=by
    rw [chartB_axes]
    have price: b^2≤ -G e z 0 0:=(amb e z hz).2.2.2.1
    linarith only [price,sq_pos_of_pos bp]
  have fullG(e:I)(he:e∈F)(x:V)(hx:x∈U):
      chartB (G e) (j e x) (n e x) (n e x)= -1 ∧
      (∀v,chartB (G e) (j e x) (n e x) (fderiv ℝ (j e) x v)=0) ∧
      actualGraphImmersionMaximalGauge (G e) (j e) (n e) x=0 ∧
      chartB (G e) (j e x) (eAxis 0) (eAxis 0)<0 ∧
      chartB (G e) (j e x) (n e x) (eAxis 0)<0:=by
    have hw:=KW (into e he hx)
    have g:=geo e x (Us hx) hw
    exact ⟨g.2.1,g.2.2.1,g.2.2.2.1,vert e _ hw,g.2.2.2.2⟩
  have normal(e:I)(he:e∈F):ContDiffOn ℝ ∞ (n e) U:=by
    have hsub:ContDiffOn ℝ ∞ (h e) U:=(hs e).mono Us
    have ppos:∀x∈U,0<stationaryGraphPressure (G e) (P e) (j e x):=fun x hx=>
      (geo e x (Us hx) (KW (into e he hx))).1
    exact c30rTod5_the_actual_positive_pressure_along_the_same_tilted_graph_makes_its_exact_written_normal_smooth
      (G e) (h e) U W isOpen_ball hsub (gs e) (fun z hz=>(neg e z hz).ne)
      (fun x hx=>KW (into e he hx)) ppos
  obtain ⟨a,ap,M,M1,angle⟩:=
    c30rTod5_the_actual_small_extreme_old_graphs_pay_their_same_time_angle_uniformly_at_every_real_comparison_center
      F G U W K S₀ isOpen_ball Wo KW (d/8) B bI l (by positivity) B0 bI0 lp
      (fun e _=>gs e)
      (fun e _ z hz=>⟨isUnit_iff_ne_zero.mpr (neg e z hz).ne,(amb e z hz).2.1,(amb e z hz).2.2.1⟩)
      (fun e _ i j n hn z hz=>bounds e i j n hn z (KW hz))
      (fun e _ z hz=>(amb e z (KW hz)).2.2.2.2.2.1)
      (fun e _ z hz=>(amb e z (KW hz)).2.2.2.2.1) h n (fun e _=>(hs e).mono Us)
      normal (fun e he x hx=>KW (into e he hx)) fullG
      (fun e he y Y x hx=>by
        have w:=tod5_true_four_spatial_cube_smallness_stays_strictly_inside_its_actual_old_ball p y x d dp Y hx
        exact ⟨w,into e he w⟩)
  obtain ⟨R,R0,m,mp,ests⟩:=
    c30rTod5_one_uniform_actual_original_time_angle_and_clock_square_pay_the_real_old_roofs_full_slope_and_positive_conormal_pressure
      M B l b M1 B0 lp bp
  obtain ⟨ηa,ηap,aSmall⟩:=small (a/4) (by positivity)
  let θ:=min η₀ ηa
  let J:Type _ := {e:I// ε e<θ}
  have θp:0<θ:=lt_min η₀p ηap
  have FF(e:J):e.val∈F:=e.property.trans_le (min_le_left _ _)
  have jK(e:J)(x:V)(hx:x∈S₀):j e.val x∈K:=into e.val (FF e) (Ssub hx)
  have value(e:J)(x:V)(hx:x∈S₀):
    ‖fderiv ℝ (h e.val) x‖≤R ∧ ‖(actualGraphFullJetDisplay (h e.val) x).2.2‖≤R ∧
        m≤actualGraphNativeFullJetPressure (G e.val) (actualGraphFullJetDisplay (h e.val) x):=by
    let z:=j e.val x
    have hw:=KW (jK e x hx)
    have g:=amb e.val z hw
    have a':=angle e.val (FF e) x hx (fun y Y=>
      aSmall e.val (e.property.trans_le (min_le_right _ _)) y
        (Us (tod5_true_four_spatial_cube_smallness_stays_strictly_inside_its_actual_old_ball p x y d dp hx Y)))
    have q:=fullG e.val (FF e) x (Ssub hx)
    have entry(i j:Ix4):|G e.val z i j|≤B:=by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using (bounds e.val i j 0 (by norm_num) z hw)
    exact ests (G e.val) (h e.val) x (n e.val x)
      (((hs e.val).contDiffAt (Uo.mem_nhds (Us (Ssub hx)))).differentiableAt (by simp))
      g.2.1 (isUnit_iff_ne_zero.mpr (neg e.val z hw).ne) g.2.2.1 g.2.2.2.2.1 g.2.2.2.1
      entry q.1 q.2.2.2.2 q.2.1 a'
  have weak(e:J):∀φ:V→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆S₀→
      (∫y,stationaryGraphWeakIntegrand
        (fun z i=>actualGraphVerticalFrozenJetFlux (G e.val) i.succ (actualGraphFullJetDisplay (h e.val) z))
        (actualGraphVerticalOriginalLowerSource (G e.val)∘actualGraphFullJetDisplay (h e.val)) φ y)=0:=by
    intro φ fs _ supp
    exact c30rTod6_a_genuinely_maximal_positive_finite_end_graph_pays_every_test_supported_on_its_actual_bounded_annulus_with_the_same_spacetime_source
      (G e.val) (h e.val) p (d/2) ⟨W,Wo⟩ (gs e.val) (neg e.val)
      (fun z hz=>(amb e.val z hz).2.1) (fun z hz=>(amb e.val z hz).2.2.1)
      (((hs e.val).mono (Ssub.trans Us)).of_le (by simp))
      (fun x hx=>KW (jK e x hx))
      (fun x hx=>by
        have g:=geo e.val x (Us (Ssub hx)) (KW (jK e x hx))
        exact ⟨g.1,g.2.2.1,g.2.2.2.1⟩)
      φ fs supp
  let C:=B+bI+B*‖eAxis 0‖
  have C0:0≤C:=by dsimp only [C];positivity
  have Bc:B≤C:=by dsimp only [C];nlinarith only [bI0,mul_nonneg B0 (norm_nonneg (eAxis 0))]
  have B₁c:bI≤C:=by dsimp only [C];nlinarith only [B0,mul_nonneg B0 (norm_nonneg (eAxis 0))]
  have Btc:B*‖eAxis 0‖≤C:=by dsimp only [C];linarith only [B0,bI0]
  have mat(e:J):=c30rTod5_a_true_componentwise_two_jet_price_controls_its_physical_whole_metric_and_the_differentiated_time_row_operator
    (G e.val) W K Wo KW B B0 (gs e.val) (fun i k n hn z hz=>bounds e.val i k n hn z (KW hz))
  have coframe(e:J)(z:E)(hz:z∈K):
      (G e.val z).transpose=G e.val z ∧ G e.val z 0 0<0 ∧
      ∃L:E≃L[ℝ]E,∀v w,actualFillingPair4 (G e.val z) v w=graphMinkowskiPair (L v) (L w):=by
    have g:=amb e.val z (KW hz)
    obtain ⟨L,read⟩:=g.2.2.1
    refine ⟨g.2.1,?_,L,?_⟩
    · have he:=vert e.val z (KW hz)
      rwa [chartB_axes] at he
    · intro v w
      have pair:chartB (G e.val) z w v=actualFillingPair4 (G e.val z) v w:=by
        rw [chartB_eval]
        unfold actualFillingPair4
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _=>?_ )
        ring
      rw [←pair,read]
      unfold graphMinkowskiPair
      simp only [mul_comm]
  obtain ⟨qR,qRp,β,D,Hβ,_,D0,hold⟩:=
    c30rTod5_the_real_old_extreme_roof_family_owns_a_uniform_first_holder_jet_from_its_true_indexed_physical_maximal_equations
      (fun e:J=>G e.val) (fun e:J=>h e.val) W K Wo KW Kv p (d/2) R m C ν (half_pos dp) R0 mp C0 νp
      (fun e=>(mat e).1)
      (fun e z zk=>by
        obtain ⟨G₀,G₁,Gt,Gt₁⟩:=(mat e).2 z zk
        have v:=amb e.val z (KW zk)
        exact ⟨G₀.trans Bc,v.2.2.2.2.2.2.trans B₁c,v.1,G₁.trans Bc,Gt.trans Btc,Gt₁.trans Btc⟩)
      coframe (fun e=>((hs e.val).mono (Ssub.trans Us)).of_le (by simp))
      (fun e x hx=>(value e x hx).1)
      (fun e x hx=>⟨jK e x hx,(value e x hx).2⟩) weak
  let ρ:=min (qR/2) (d/4)
  have ρp:0<ρ:=lt_min (half_pos qRp) (by positivity)
  have hS:closedBall p ρ⊆S₀:=closedBall_subset_ball ((min_le_right _ _).trans_lt (by linarith only [dp]))
  have hR:closedBall p ρ⊆ball p qR:=closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self qRp))
  refine ⟨ρ/2,half_pos ρp,(ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self ρp.le))).trans (hS.trans (Ssub.trans Us)),m,mp,?_⟩
  intro a ap
  let δ:=min a (a*Real.sqrt m/(4*(3*B₀+1)))
  have δp:0<δ:=lt_min ap (div_pos (mul_pos ap (Real.sqrt_pos.mpr mp)) (by positivity))
  obtain ⟨v,vp,sl⟩:=c30rTod5_every_actual_small_physical_roof_on_one_common_holder_ball_has_the_same_three_uniformly_small_native_first_slopes
    p S₀ isOpen_ball ρ D β ρp D0 Hβ hS δ δp
  obtain ⟨ηv,ηvp,height⟩:=small v vp
  let η:=min θ (min ηv (a*Real.sqrt m/4))
  refine ⟨η,lt_min θp (lt_min ηvp (by positivity)),?_⟩
  intro e he x hx
  let e':J:=⟨e,he.trans_le (min_le_left _ _)⟩
  have xx:x∈closedBall p (ρ/2):=ball_subset_closedBall hx
  have xS:x∈S₀:=hS (closedBall_subset_closedBall (half_le_self ρp.le) xx)
  have xW:=KW (jK e' x xS)
  have hp':m≤actualGraphNativeFullJetPressure (G e) (actualGraphFullJetDisplay (h e) x):=(value e' x xS).2.2
  have dprice:=sl (h e) ((hs e).mono (Ssub.trans Us))
    (fun y hy=>height e (he.trans_le ((min_le_right _ _).trans (min_le_left _ _))) y (Us (Ssub (hS hy))))
    (fun y hy z hz i=>(hold e' i).2 y (hR hy) z (hR hz)) x xx
  refine ⟨xW,hp',fun i=>(dprice i).trans (min_le_left _ _),?_⟩
  have out:=c30rTod5_the_same_actual_extreme_lapse_is_bounded_by_its_written_small_time_column_and_all_three_true_height_columns
    (G e) (h e) x (T e (j e x)) (chartB (G e) (j e x) (n e x) (T e (j e x))) (ε e) δ m B₀
    (ep e).le δp.le mp B₀₀ (amb e _ xW).2.1 (isUnit_iff_ne_zero.mpr (neg e _ xW).ne) hp'
    (Tprice e _ xW).1 (Tprice e _ xW).2 dprice rfl
  apply out.trans_lt
  have εsmall:ε e<a*Real.sqrt m/4:=he.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have rate:δ*(3*B₀)≤a*Real.sqrt m/4:=by
    have h:=min_le_right a (a*Real.sqrt m/(4*(3*B₀+1)))
    have k:δ*(4*(3*B₀+1))≤a*Real.sqrt m:=(le_div_iff₀ (by positivity)).mp h
    nlinarith only [k,δp.le]
  exact (div_lt_iff₀ (Real.sqrt_pos.mpr mp)).mpr
    (by linarith only [εsmall,rate,mul_pos ap (Real.sqrt_pos.mpr mp)])
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_physical_extreme_roofs_of_all_admitted_sharp_solutions_pay_their_small_time_leg_and_three_small_slopes_and_killing_lapse_uniformly
