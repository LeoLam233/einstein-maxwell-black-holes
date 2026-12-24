import C30RTod6TheSameUncutZeroGraphOnEveryActualDegenerateEndPaysItsRealBufferedWeakEquationAndUniformlyVanishingHolderSlopesBeforeAnySecondDerivativeEstimate
import C30RTod6OneActualNonstationaryExtremeRoofWithItsTrueSmallSlopesAndAllMetricJetsPaysEverySubcriticalSpatialDerivativeOnAFixedInnerBall
import C30RTod5OneActualExtremePhysicalWindowOfTheOldGraphAutomaticallyPaysTheWholeUniformLocalSlopePressureAndMaximalWeakBookR2
namespace EMClassification.Tod4
open Set Filter Function Matrix Metric Topology TopologicalSpace C30RSeatEnds
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₃" => (RModel.prod I₂)
open MeasureTheory
open scoped Matrix.Norms.Elementwise BigOperators
private theorem trueOldOriginalRoofFrobeniusNQ
    (G:ℝ→Cov2)(h:ℝ→V→ℝ)(W K:Set E)(Wo:IsOpen W)(KW:K⊆W)(Kv:Convex ℝ K)
    (x:V)(d η R m B B₁ a:ℝ)(dp:0<d)(ηp:0<η)(R0:0≤R)(mp:0<m)(B0:0≤B)(B₁0:0≤B₁)(ap:0<a)
    (gS:∀ε∈Ioo (0:ℝ) η,∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G ε z i j) W)
    (gP:∀ε∈Ioo (0:ℝ) η,∀i j:Ix4,∀n:ℕ,n≤2→∀z∈K,
      ‖iteratedFDeriv ℝ n (fun w=>G ε w i j) z‖≤B)
    (gV:∀ε∈Ioo (0:ℝ) η,∀z∈K,‖(G ε z)⁻¹‖≤B₁∧(G ε z).det≤ -a∧
      (G ε z).transpose=G ε z ∧ G ε z 0 0<0 ∧
      ∃L:E≃L[ℝ]E,∀v w,actualFillingPair4 (G ε z) v w=graphMinkowskiPair (L v) (L w))
    (hs:∀ε∈Ioo (0:ℝ) η,ContDiffOn ℝ ∞ (h ε) (ball x d))
    (graph:∀ε∈Ioo (0:ℝ) η,∀y∈ball x d,
      let q:=actualGraphFullJetDisplay (h ε) y
      actualGraphNativeFullJetEvent q∈K ∧
      ‖fderiv ℝ (h ε) y‖≤R ∧ ‖q.2.2‖≤R ∧ m≤actualGraphNativeFullJetPressure (G ε) q)
    (weak:∀ε∈Ioo (0:ℝ) η,∀φ:V→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆ball x d→
      (∫y,stationaryGraphWeakIntegrand
        (fun z i=>actualGraphVerticalFrozenJetFlux (G ε) i.succ (actualGraphFullJetDisplay (h ε) z))
        (actualGraphVerticalOriginalLowerSource (G ε)∘actualGraphFullJetDisplay (h ε)) φ y)=0)
    (small:∀c>0,∃s>0,∀ε∈Ioo (0:ℝ) s,∀y∈ball x d,|h ε y|≤c):
    ∃r>0,∃α D:ℝ,0<α ∧ α<1 ∧ 0≤D ∧
      (∀ε∈Ioo (0:ℝ) η,∀i:Ix3,ActualGraphLocalScalarHolderBound (ball x r) α D (graphDir (endUnitAxis i) (h ε))) ∧
      ∀b>0,∃ε₀>0,ε₀≤η ∧ ∀ε∈Ioo (0:ℝ) ε₀,∀y∈ball x r,∀i:Ix3,|fderiv ℝ (h ε) y (endUnitAxis i)|≤b:=by
  let I:=Ioo (0:ℝ) η
  let C:=B+B₁+B*‖eAxis 0‖
  have C0:0≤C:=by dsimp only [C];positivity
  have Bc:B≤C:=by dsimp only [C];nlinarith only [B₁0,mul_nonneg B0 (norm_nonneg (eAxis 0))]
  have B₁c:B₁≤C:=by dsimp only [C];nlinarith only [B0,mul_nonneg B0 (norm_nonneg (eAxis 0))]
  have Btc:B*‖eAxis 0‖≤C:=by dsimp only [C];linarith only [B0,B₁0]
  have mat(ε:I):=c30rTod5_a_true_componentwise_two_jet_price_controls_its_physical_whole_metric_and_the_differentiated_time_row_operator
    (G ε) W K Wo KW B B0 (gS ε ε.property) (gP ε ε.property)
  obtain ⟨r,rp,α,D,αp,α₁,D0,hold⟩:=
    c30rTod5_the_real_old_extreme_roof_family_owns_a_uniform_first_holder_jet_from_its_true_indexed_physical_maximal_equations
      (fun ε:I=>G ε) (fun ε:I=>h ε) W K Wo KW Kv x d R m C a dp R0 mp C0 ap
      (fun ε=>(mat ε).1)
      (fun ε z zk=>by
        obtain ⟨G₀,G₁,Gt,Gt₁⟩:=(mat ε).2 z zk
        have v:=gV ε ε.property z zk
        exact ⟨G₀.trans Bc,v.1.trans B₁c,v.2.1,G₁.trans Bc,Gt.trans Btc,Gt₁.trans Btc⟩)
      (fun ε z zk=>(gV ε ε.property z zk).2.2)
      (fun ε=>(hs ε ε.property).of_le (by simp)) (fun ε y hy=>(graph ε ε.property y hy).2.1)
      (fun ε y hy=>⟨(graph ε ε.property y hy).1,(graph ε ε.property y hy).2.2.1,(graph ε ε.property y hy).2.2.2⟩)
      (fun ε=>weak ε ε.property)

  obtain ⟨r₁,r₁p,small₁⟩:=c30rTod5_the_same_genuine_old_extreme_roof_weak_equation_and_small_height_force_vanishing_of_all_three_own_first_columns_on_a_fixed_true_inner_ball G h W K Wo KW Kv x d η R m B B₁ a dp ηp R0 mp B0 B₁0 ap gS gP gV hs graph weak small
  refine ⟨min r r₁,lt_min rp r₁p,α,D,αp,α₁,D0,fun ε he i=>actualGraph_local_Holder_mono_domain _ _ (ball_subset_ball (min_le_left _ _)) α D _ (hold (⟨ε,he⟩:I) i),?_⟩
  intro b bp
  obtain ⟨ε₀,ep,sub,pay⟩:=small₁ b bp
  exact ⟨ε₀,ep,sub,fun ε he y hy=>pay ε he y (ball_subset_ball (min_le_right _ _) hy)⟩

variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- On the old graph itself the actual unscaled physical metric and native maximal
law give the weak equation and slope reserve.  All powers of its true height
therefore persist at every derivative, on one original spatial ball. -/
theorem c30rTod6_the_same_old_unit_metric_and_original_Jacobi_graph_force_every_fixed_alpha_spatial_jet_from_its_own_subcritical_height_prices
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (u:Q→ℝ)(X:ℝ→E→M)(r₀:H.actualOutsideOpen)(h:ℝ→V→ℝ)(p:V)
 (U:Opens V)(W:Opens E)(pU:p∈U)(pW:actualAxisRepack.symm (0,p)∈W)
 (η b l B B₁ ν:ℝ)(ηp:0<η)(bp:0<b)(lp:0<l)(B0:0≤B)(I0:0≤B₁)(vp:0<ν):
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 let j:=fun ε=>actualGraphTiltedRepackImmersion (h ε)
 let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) H.g
 ContMDiff CutModel RModel ∞ u→
 (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H u q))→
 (∀ε∈Ioo (0:ℝ) η,ContMDiffOn NativeSpaceTimeModel STModel ∞ (X ε) W ∧ MapsTo (X ε) W H.outside ∧
   (∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G ε z i j) W) ∧
   (∀i j:Ix4,∀n:ℕ,n≤2→∀z∈W,‖iteratedFDeriv ℝ n (fun w=>G ε w i j) z‖≤B) ∧
   ∀z∈W,(G ε z).det≤ -ν ∧ (G ε z).transpose=G ε z ∧
     (∃L:E≃L[ℝ]E,∀v w,chartB (G ε) z v w=graphMinkowskiPair (L v) (L w)) ∧
     b^2≤ -G ε z 0 0 ∧ l≤graphActualClockSquare (G ε) (axisRead 0) z ∧
     graphMatrixPrice (G ε z)⁻¹ B₁ ∧ ‖(G ε z)⁻¹‖≤B₁)→
 (∀n:ℕ,∀i j:Ix4,∃C≥0,∀ε∈Ioo (0:ℝ) η,∀z∈W,‖iteratedFDeriv ℝ n (fun w=>G ε w i j) z‖≤C)→
 (∀ε∈Ioo (0:ℝ) η,ContDiffOn ℝ ∞ (h ε) U ∧ ∀x∈U,j ε x∈W→∃q:Q,X ε (j ε x)=(N.product (u q,q)).val)→
 (∀γ∈Ioo (0:ℝ) 1,∃C≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈U,|h ε x|≤C*ε^γ)→
 ∃r>0,closedBall p r⊆U ∧ ∃m>0,∃θ>0,θ≤η ∧
 (∀ε∈Ioo (0:ℝ) θ,∀x∈closedBall p r,j ε x∈W ∧ m≤actualGraphNativeFullJetPressure (G ε) (actualGraphFullJetDisplay (h ε) x)) ∧
 ∀σ∈Ioo (0:ℝ) 1,∀n:ℕ,∃C≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈closedBall p r,
   ‖iteratedFDeriv ℝ n (h ε) x‖≤C*ε^σ:=by
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro j G us old ambient allOrders hits height
 have small(t:ℝ)(tp:0<t):∃s>0,∀ε∈Ioo (0:ℝ) s,∀x∈U,|h ε x|≤t:=by
   obtain ⟨C,hC,δ,δp,rate⟩:=height (1/2) (by constructor <;> norm_num)
   have ct:Continuous (fun ε:ℝ=>C*ε^(1/2:ℝ)):=continuous_const.mul (Real.continuous_rpow_const (by norm_num))
   have zv:C*(0:ℝ)^(1/2:ℝ)=0:=by rw [Real.zero_rpow (by norm_num : (1/2:ℝ)≠0),mul_zero]
   have thin:Tendsto (fun ε:ℝ=>C*ε^(1/2:ℝ)) (𝓝 0) (𝓝 0):=by simpa only [zv] using ct.continuousAt (x:=0) |>.tendsto
   have near:{ε:ℝ|C*ε^(1/2:ℝ)<t}∈𝓝 0:=thin (Iio_mem_nhds tp)
   obtain ⟨s,sp,sm⟩:=Metric.mem_nhds_iff.mp near
   refine ⟨min δ s,lt_min δp sp,?_⟩
   intro ε he x hx
   have eb:ε∈ball (0:ℝ) s:=by simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_pos he.1] using he.2.trans_le (min_le_right _ _)
   exact (rate ε ⟨he.1,he.2.trans_le (min_le_left _ _)⟩ x hx).trans (le_of_lt (sm eb))
 have original(ε:ℝ)(ep:ε∈Ioo (0:ℝ) η)(z:E)(zw:z∈W):= (ambient ε ep).2.2.2.2 z zw
 obtain ⟨K,Kc,Kv,KW,r,rp,θ,θp,θη,R,R0,m,mp,reg⟩:=
    c30rTod5_the_same_old_maximal_graph_and_its_real_small_extreme_roof_pay_all_local_nonautonomous_equation_inputs_after_one_fixed_buffer_choice
      N Qe u X r₀ h U U.isOpen p pU W W.isOpen pW η b l B B₁ ηp bp lp B0 I0
      us old (fun ε ep=>⟨(ambient ε ep).1,(ambient ε ep).2.1⟩) hits
      (fun ε ep=>(ambient ε ep).2.2.1)
      (fun ε ep z hz=>by
        have hh:=original ε ep z hz
        exact ⟨hh.1.trans_lt (neg_lt_zero.mpr vp),hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1⟩)
      (fun ε ep=>(ambient ε ep).2.2.2.1) small
 obtain ⟨s,sp,sU⟩:=Metric.isOpen_iff.mp U.isOpen p pU
 let rA:=min r s
 have rAp:0<rA:=lt_min rp sp
 have rU:ball p rA⊆U:=(ball_subset_ball (min_le_right _ _)).trans sU
 have rr:ball p rA⊆ball p r:=ball_subset_ball (min_le_left _ _)
 have eη{ε:ℝ}(h:ε∈Ioo (0:ℝ) θ):ε∈Ioo (0:ℝ) η:=⟨h.1,h.2.trans_le θη⟩
 have coframe(ε:ℝ)(he:ε∈Ioo (0:ℝ) θ)(z:E)(hz:z∈W):
     ‖(G ε z)⁻¹‖≤B₁ ∧ (G ε z).det≤ -ν ∧ (G ε z).transpose=G ε z ∧ G ε z 0 0<0 ∧
     ∃L:E≃L[ℝ]E,∀v w,actualFillingPair4 (G ε z) v w=graphMinkowskiPair (L v) (L w):=by
   have hh:=original ε (eη he) z hz
   have time:G ε z 0 0<0:=by linarith only [sq_pos_of_pos bp,hh.2.2.2.1]
   obtain ⟨L,read⟩:=hh.2.2.1
   refine ⟨hh.2.2.2.2.2.2,hh.1,hh.2.1,time,L,?_⟩
   intro v w
   have pair:chartB (G ε) z w v=actualFillingPair4 (G ε z) v w:=by
     rw [chartB_eval];unfold actualFillingPair4
     apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_mul]
     refine Finset.sum_congr rfl (fun j _=>?_);ring
   rw [←pair,read]
   unfold graphMinkowskiPair
   simp only [mul_comm]
 obtain ⟨r₁,r₁p,α,D,ap,a1,Dp,holder,dec⟩:=trueOldOriginalRoofFrobeniusNQ G h W K W.isOpen KW Kv p rA θ R m B B₁ ν rAp θp R0 mp B0 I0 vp
   (fun ε he=>(ambient ε (eη he)).2.2.1) (fun ε he i j n hn z hz=>(ambient ε (eη he)).2.2.2.1 i j n hn z (KW hz))
   (fun ε he z hz=>coframe ε he z (KW hz)) (fun ε he=>(reg ε he).1.mono rr)
   (fun ε he x hx=>(reg ε he).2.1 x (rr hx))
   (fun ε he φ fs fc supp=>(reg ε he).2.2 φ fs fc (supp.trans rr))
   (fun t tp=>by obtain ⟨δ,δp,hm⟩:=small t tp; exact ⟨δ,δp,fun ε he x hx=>hm ε he x (rU hx)⟩)
 let rB:=min rA r₁
 have one:ball p rB⊆ball p rA:=ball_subset_ball (min_le_left _ _)
 have two:ball p rB⊆ball p r₁:=ball_subset_ball (min_le_right _ _)
 obtain ⟨R₀,R₀p,rate⟩:=
    c30rTod6_the_original_extreme_nonlinear_roof_with_its_own_time_source_and_ambient_metric_jets_pays_each_derivative_at_every_strictly_subcritical_rate
      G h W K p rB θ α D m l ν B B₁ Kc Kv KW (lt_min rAp r₁p) θp ap a1 Dp mp lp vp B0 I0 (fun ε he=>by
        refine ⟨fun z hz=>?_,(ambient ε (eη he)).2.2.1,fun i j n hn z hz=>(ambient ε (eη he)).2.2.2.1 i j n hn z (KW hz),
          (reg ε he).1.mono (one.trans rr),fun x hx=>?_,fun i=>actualGraph_local_Holder_mono_domain _ _ two α D _ (holder ε he i),fun φ fs fc hφ=>(reg ε he).2.2 φ fs fc ((hφ.trans one).trans rr)⟩
        · have cf:=coframe ε he z hz
          exact ⟨cf.2.1,cf.2.2.1,(original ε (eη he) z hz).2.2.2.2.1,cf.1,cf.2.2.2.1,cf.2.2.2.2⟩
        · have gr:=(reg ε he).2.1 x (rr (one hx))
          exact ⟨gr.1,gr.2.2.2⟩)
      (fun t tp=>by obtain ⟨δ,δp,dθ,out⟩:=dec t tp;exact ⟨δ,⟨δp,dθ⟩,fun ε he x hx=>out ε he x (two hx)⟩)
      (fun n i j=>by obtain ⟨C,Cp,g⟩:=allOrders n i j;exact ⟨C,Cp,fun ε he z hz=>g ε (eη he) z (KW hz)⟩)
      (fun γ sg=>by obtain ⟨C,Cp,δ,δp,hB⟩:=height γ sg;exact ⟨C,Cp,δ,δp,fun ε he x hx=>hB ε he x (rU (one hx))⟩)
 have inner:closedBall p R₀⊆ball p rB:=closedBall_subset_ball R₀p.2
 refine ⟨R₀,R₀p.1,inner.trans (one.trans rU),m,mp,θ,θp,θη,?_,rate⟩
 intro ε he x hx
 have gr:=(reg ε he).2.1 x (rr (one (inner hx)))
 exact ⟨KW gr.1,gr.2.2.2⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_old_unit_metric_and_original_Jacobi_graph_force_every_fixed_alpha_spatial_jet_from_its_own_subcritical_height_prices
