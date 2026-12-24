import C30RTod6OneTrueZeroGravityEndOfTheUnchangedUncutLeafHasItsActualFixedAlphaMaximalEquationUniformPressureAndPhysicalObserverOnTheSameOriginalRoom
import C30RTod5TheGenuineAlreadySolvedExtremeOldRoofWithItsOwnOriginalMetricPricesHasAllThreeNativeFirstSlopesUniformlyVanishingOnOneRealInteriorBallR2
import C30RTod5EveryAlreadySolvedSmallPhysicalExtremeRoofOnOneTrueSharpRoomHasUniformlyVanishingSlopesAndOriginalKillingPairingWithoutChoosingASecondGraph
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
private theorem trueOldAndGeneralFirstJetMT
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
variable {M S C:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C][CompactSpace C][PreconnectedSpace C][Nonempty C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- The same physical zero section supplies a fixed convex event buffer,
the complete nonstationary weak law, a common Holder modulus for its
true first derivatives and their uniform decay.  The extra neighborhood
only restricts the original chart, for example to its all-order ambient
tensor room.  No derivative estimate for the roof is taken as an input. -/
theorem c30rTod6_the_same_uncut_extreme_end_pays_its_own_uniform_first_holder_slopes_and_true_weak_equation_on_every_prescribed_physical_angular_neighborhood
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (u:Q→ℝ)(gap:∀z∈H.outside,c30rOriginalF H z<1)
    (e:OpenPartialHomeomorph Q (ℝ×C))(rot:StationaryFlow C)(a b l:ℝ)
    (B:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e rot l)
    (et:e.target=Ioi a×ˢ(univ:Set C))(h:ℝ×C→ℝ):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let σ:=orientedStationaryTime B.up 1
    ContMDiffOn I₃ CutModel ∞ e.symm e.target→ContMDiff CutModel RModel ∞ u→
    (∀q,c30rZeroPhysicalGraphLaw N Qe q (c30rNativeHeight H u q))→
    ContMDiffOn I₃ RModel ∞ h (Ioi b×ˢ(univ:Set C))→
    (∀d>b,∀α:C,h (d,α)=σ*u (e.symm (d,rot.eval (-h (d,α)) (B.Φ (α,-(Real.exp (-d)*h (d,α)))))))→
    (∃ε₀>0,∃C₀≥0,∀ε∈Ioo (0:ℝ) ε₀,∀y∈Icc (1/4:ℝ) 4,∀α:C,
      b< -Real.log (ε*y) ∧ |ε*h (-Real.log (ε*y),α)|≤C₀*ε^(1-(1/2:ℝ)))→
    ∀i:C,let k:=chartAt Ω i
      let p:=c30rTod5ExtremeRatioOneSpatialFoot (k i)
      let F:=c30rTod5CanonicalTravelSlots
      let X:=fun ε=>originalChargedScaledCorotatingEvent B.J i B.Γ B.Φ ε∘c30rTod5OriginalFixedAlphaCoordinateChange k B.Φ (-1)
      let w:=fun ε (x:V)=>ε*h (-Real.log (ε*x 0),k.symm (x 1,x 2))
      let q:=fun ε (z:E)=>e.symm (-Real.log (ε*(F z).2.1),rot.eval (-((F z).1/ε)) (B.Φ (k.symm (F z).2.2,-((F z).2.1*(F z).1))))
      let Y:=fun ε z=>(N.product (σ*((F z).1/ε),q ε z)).val
      let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe 0)
      let g:=fun ε=>restMassActualNativeSpacetimeTensorPull (Y ε) (c30rGlobalSharpTensor Qe 0)
      ∀U:Opens E,actualAxisRepack.symm (0,p)∈U→
        ∃(W:Opens E)(K:Set E)(r θ α D m ℓ ν A A₁:ℝ), (W:Set E)⊆U ∧
          actualAxisRepack.symm (0,p)∈W ∧ IsCompact K ∧ Convex ℝ K ∧ K⊆W ∧
          0<r ∧ 0<θ ∧ 0<α ∧ α<1 ∧ 0≤D ∧ 0<m ∧ 0<ℓ ∧ 0<ν ∧ 0≤A ∧ 0≤A₁ ∧
          (∀ε∈Ioo (0:ℝ) θ,EqOn (G ε) (g ε) W ∧
            (∀z∈W,(g ε z).det≤ -ν ∧ (g ε z).transpose=g ε z ∧
              ℓ≤graphActualClockSquare (g ε) (axisRead 0) z ∧ ‖(g ε z)⁻¹‖≤A₁ ∧ g ε z 0 0<0 ∧
              ∃L:E≃L[ℝ]E,∀v w,actualFillingPair4 (g ε z) v w=graphMinkowskiPair (L v) (L w)) ∧
            (∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>g ε z i j) W) ∧
            (∀i j:Ix4,∀n:ℕ,n≤2→∀z∈K,‖iteratedFDeriv ℝ n (fun w=>g ε w i j) z‖≤A) ∧
            ContDiffOn ℝ ∞ (w ε) (ball p r) ∧
            (∀x∈ball p r,let j:=actualGraphFullJetDisplay (w ε) x
               actualGraphNativeFullJetEvent j∈K ∧ m≤actualGraphNativeFullJetPressure (g ε) j ∧ x 0∈Ioo (1/4:ℝ) 4) ∧
            (∀i:Ix3,ActualGraphLocalScalarHolderBound (ball p r) α D (graphDir (endUnitAxis i) (w ε))) ∧
            (∀φ:V→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆ball p r→
             (∫x,stationaryGraphWeakIntegrand (fun y a=>actualGraphVerticalFrozenJetFlux (g ε) a.succ (actualGraphFullJetDisplay (w ε) y))
              (actualGraphVerticalOriginalLowerSource (g ε)∘actualGraphFullJetDisplay (w ε)) φ x)=0)) ∧
          ∀t>0,∃η∈Ioc (0:ℝ) θ,∀ε∈Ioo (0:ℝ) η,∀x∈ball p r,∀j:Ix3,|fderiv ℝ (w ε) x (endUnitAxis j)|≤t:=by
    classical
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    intro σ es us law hs read half i k p F X w q Y G g U pU
    obtain ⟨O,O₃,r₀,d₀,m₀,M₀,r₀p,d₀p,m₀p,M₁,pO,rO,ad,obs⟩:=
      c30rTod6_the_actual_zero_parameter_fixed_alpha_regraph_of_the_uncut_horizontal_section_pays_an_original_open_maximal_equation_and_a_uniform_spacelike_reserve_at_every_true_angular_mark
       N Qe u gap e rot a b l B et h es us law hs read half i
    obtain ⟨W₁,d₁,A,A₁,ν,ℓ,mT,drift,LL,dp,Ap,A₁p,νp,ℓp,mTp,_,_,p₁,sw,window⟩:=B.raw i
    obtain ⟨d₂,hd₂,measured⟩:=obs 1 zero_lt_one
    obtain ⟨η₀,ηp,C₀,Cp,halfH⟩:=half
    let W:Opens E:=O⊓(W₁⊓U)
    have pW:actualAxisRepack.symm (0,p)∈W:=⟨pO,p₁,pU⟩
    have ratio:p 0∈Ioo (1/4:ℝ) 4:=(sw p₁).2
    let V₀:Set V:=ball p r₀∩(fun x:V=>x 0)⁻¹' Ioo (1/4:ℝ) 4
    have vo:IsOpen V₀:=isOpen_ball.inter (isOpen_Ioo.preimage (show V →L[ℝ] ℝ from PiLp.proj 2 (fun _:Ix3=>ℝ) (0:Ix3)).continuous)
    have pv:p∈V₀:=⟨mem_ball_self r₀p,ratio⟩
    obtain ⟨K,Kc,Kv,KW,d,dpos,c,cp,ballV,graphK,_⟩:=
       c30rTod5_one_true_fixed_alpha_spacetime_room_contains_a_convex_buffer_for_whole_small_event_roofs_and_their_real_spatial_comparison_cubes W W.isOpen V₀ vo p pv pW
    have vsmall(t:ℝ)(tp:0<t):∃s>0,∀ε∈Ioo (0:ℝ) s,∀x∈V₀,|w ε x|≤t:=by
      have ct:Continuous (fun ε:ℝ=>C₀*ε^(1-(1/2:ℝ))):=continuous_const.mul (Real.continuous_rpow_const (by norm_num))
      have zv:C₀*(0:ℝ)^(1-(1/2:ℝ))=0:=by rw [Real.zero_rpow (by norm_num : 1-(1/2:ℝ)≠0),mul_zero]
      have thin:Tendsto (fun ε:ℝ=>C₀*ε^(1-(1/2:ℝ))) (𝓝 0) (𝓝 0):=by simpa only [zv] using ct.continuousAt (x:=0) |>.tendsto
      have near:{ε:ℝ|C₀*ε^(1-(1/2:ℝ))<t}∈𝓝 0:=thin (Iio_mem_nhds tp)
      obtain ⟨s,sp,sm⟩:=Metric.mem_nhds_iff.mp near
      refine ⟨min s η₀,lt_min sp ηp,?_⟩
      intro ε he x xv
      have eb:ε∈ball (0:ℝ) s:=by simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_pos he.1] using he.2.trans_le (min_le_left _ _)
      exact ((halfH ε ⟨he.1,he.2.trans_le (min_le_right _ _)⟩ _ ⟨xv.2.1.le,xv.2.2.le⟩ _).2).trans (le_of_lt (sm eb))
    obtain ⟨s,sp,hsmall⟩:=vsmall c cp
    let θ:=min s (min d₁ d₂)
    have θp:0<θ:=lt_min sp (lt_min dp hd₂.1)
    let I:=Ioo (0:ℝ) θ
    have wh{ε:ℝ}(hε:ε∈I):ε∈Ioo (0:ℝ) d₁:=⟨hε.1,hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have mh{ε:ℝ}(hε:ε∈I):ε∈Ioo (0:ℝ) d₂:=⟨hε.1,hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    have orig{ε:ℝ}(hε:ε∈I):ε∈Ioo (0:ℝ) d₀:=⟨hε.1,(mh hε).2.trans hd₂.2⟩
    have gEq{ε:ℝ}(hε:ε∈I):EqOn (G ε) (g ε) W:=fun _ hz=>(ad ε (orig hε)).2.1 hz.1
    have raw(ε:ℝ)(hε:ε∈I):=(window ε (wh hε)).2 0 ⟨le_rfl,zero_le_one⟩
    have slots(ε:ℝ)(hε:ε∈I)(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>g ε z i j) W:=
      (((raw ε hε).1 i j).mono (show (W:Set E)⊆W₁ from fun _ hz=>hz.2.1)).congr (fun z hz=>congrArg (fun T=>T i j) (gEq hε hz).symm)
    have bound(ε:ℝ)(hε:ε∈I)(i j:Ix4)(n:ℕ)(hn:n≤2)(z:E)(hz:z∈K):‖iteratedFDeriv ℝ n (fun w=>g ε w i j) z‖≤A:=by
      have germ:(fun w=>g ε w i j)=ᶠ[𝓝 z] fun w=>G ε w i j:=(W.isOpen.eventually_mem (KW hz)).mono (fun w h=>congrArg (fun T=>T i j) (gEq hε h).symm)
      rw [(germ.iteratedFDeriv ℝ n).eq_of_nhds]
      exact (raw ε hε).2.1 i j n hn z (KW hz).2.1
    have metric(ε:ℝ)(he:ε∈I)(z:E)(hz:z∈W):(g ε z).det≤ -ν ∧ (g ε z).transpose=g ε z ∧
       (∃L:E≃L[ℝ]E,∀v w,chartB (g ε) z v w=graphMinkowskiPair (L v) (L w)) ∧
       g ε z 0 0≤ -mT ∧ ℓ≤graphActualClockSquare (g ε) (axisRead 0) z ∧ ‖(g ε z)⁻¹‖≤A₁:=by
      obtain ⟨neg,sy,L,time,clk,_,iv,_⟩:=(raw ε he).2.2 z hz.2.1
      have eg:=gEq he hz
      have bb(v w:E):chartB (g ε) z v w=chartB (G ε) z v w:=by simp only [chartB_eval];rw [eg]
      have ck:graphActualClockSquare (g ε) (axisRead 0) z=graphActualClockSquare (G ε) (axisRead 0) z:=by
        simp only [c30rTod5_the_actual_affine_time_covector_has_exactly_the_negative_inverse_time_slot_of_its_written_physical_metric,eg]
      obtain ⟨iso,iq⟩:=L
      exact ⟨eg ▸ neg,eg ▸ sy,⟨iso,fun v w=>(bb v w).trans (iq v w)⟩,eg ▸ time,ck.symm ▸ clk,eg ▸ iv⟩
    have inside(ε:ℝ)(he:ε∈I)(x:V)(hx:x∈ball p d):actualGraphTiltedRepackImmersion (w ε) x∈K:=
      graphK (w ε) x (ball_subset_closedBall hx) (hsmall ε ⟨he.1,he.2.trans_le (min_le_left _ _)⟩ x (ballV (ball_subset_closedBall hx)))
    have smooth(ε:ℝ)(he:ε∈I):ContDiffOn ℝ ∞ (w ε) (ball p d):=
      (ad ε (orig he)).2.2.1.mono (fun _ hx=>rO (ballV (ball_subset_closedBall hx)).1)
    obtain ⟨R,Rp,m,mp,est⟩:=c30rTod5_one_uniform_actual_original_time_angle_and_clock_square_pay_the_real_old_roofs_full_slope_and_positive_conormal_pressure M₀ A ℓ (Real.sqrt mT) M₁ Ap ℓp (Real.sqrt_pos.mpr mTp)
    have graph(ε:ℝ)(he:ε∈I)(x:V)(hx:x∈ball p d):
        let q:=actualGraphFullJetDisplay (w ε) x
        actualGraphNativeFullJetEvent q∈K ∧ ‖fderiv ℝ (w ε) x‖≤R ∧ ‖q.2.2‖≤R ∧ m≤actualGraphNativeFullJetPressure (g ε) q:=by
      let j:=actualGraphTiltedRepackImmersion (w ε)
      let z:=j x;let n:=stationaryGraphNormalCoord (g ε) (actualGraphVerticalPhysicalSlope (w ε)) z
      have zk:=inside ε he x hx;have zw:=KW zk
      have x₀: x∈ball p r₀:=(ballV (ball_subset_closedBall hx)).1
      have qg:=(ad ε (orig he)).2.2.2 x (rO x₀) zw.1
      have ma:=metric ε he z zw
      have angles:=(measured ε (mh he) x x₀).2.2.2
      have price(i j:Ix4):|g ε z i j|≤A:=by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using bound ε he i j 0 (by decide) z zk
      refine ⟨zk,est (g ε) (w ε) x n (((smooth ε he).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
        ma.2.1 (isUnit_iff_ne_zero.mpr (ma.1.trans_lt (neg_neg_of_pos νp)).ne) ma.2.2.1 ma.2.2.2.2.1 ?_ price qg.2.1 qg.2.2.2.2 qg.2.2.1 ?_⟩
      · rw [Real.sq_sqrt mTp.le];linarith only [ma.2.2.2.1]
      · exact (neg_le_abs _).trans angles
    have weak(ε:ℝ)(he:ε∈I):∀φ:V→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆ball p d→
        (∫x,stationaryGraphWeakIntegrand (fun y a=>actualGraphVerticalFrozenJetFlux (g ε) a.succ (actualGraphFullJetDisplay (w ε) y)) (actualGraphVerticalOriginalLowerSource (g ε)∘actualGraphFullJetDisplay (w ε)) φ x)=0:=by
      intro φ fs _ supp
      exact c30rTod6_a_genuinely_maximal_positive_finite_end_graph_pays_every_test_supported_on_its_actual_bounded_annulus_with_the_same_spacetime_source (g ε) (w ε) p d W (slots ε he)
       (fun z hz=>(metric ε he z hz).1.trans_lt (neg_neg_of_pos νp))
       (fun z hz=>(metric ε he z hz).2.1) (fun z hz=>(metric ε he z hz).2.2.1)
       ((smooth ε he).of_le (by simp)) (fun x hx=>KW (inside ε he x hx))
       (fun x hx=>by
         have g₀:=(ad ε (orig he)).2.2.2 x (rO (ballV (ball_subset_closedBall hx)).1) (KW (inside ε he x hx)).1
         exact ⟨g₀.1,g₀.2.2.1,g₀.2.2.2.1⟩) φ fs supp
    have coframe(ε:ℝ)(he:ε∈I)(z:E)(hz:z∈W):‖(g ε z)⁻¹‖≤A₁ ∧ (g ε z).det≤ -ν ∧ (g ε z).transpose=g ε z ∧ g ε z 0 0<0 ∧ ∃L:E≃L[ℝ]E,∀v w,actualFillingPair4 (g ε z) v w=graphMinkowskiPair (L v) (L w):=by
      have ma:=metric ε he z hz
      obtain ⟨L,read⟩:=ma.2.2.1
      refine ⟨ma.2.2.2.2.2,ma.1,ma.2.1,ma.2.2.2.1.trans_lt (neg_neg_of_pos mTp),L,?_⟩
      intro v w
      have pair:chartB (g ε) z w v=actualFillingPair4 (g ε z) v w:=by
        rw [chartB_eval];unfold actualFillingPair4
        apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _=>?_);ring
      rw [←pair,read]
      unfold graphMinkowskiPair
      simp only [mul_comm]
    obtain ⟨r₁,r₁p,α,D,αp,α₁,Dp,holder,small⟩:=trueOldAndGeneralFirstJetMT g w W K W.isOpen KW Kv p d θ R m A A₁ ν dpos θp Rp mp Ap A₁p νp slots bound (fun ε he z hz=>coframe ε he z (KW hz)) smooth graph weak
     (fun t tp=>by obtain ⟨s,sp,q⟩:=vsmall t tp;exact ⟨s,sp,fun ε he x hx=>q ε he x (ballV (ball_subset_closedBall hx))⟩)
    let r:=min r₁ d
    have rd:ball p r⊆ball p d:=ball_subset_ball (min_le_right _ _)
    have rr:ball p r⊆ball p r₁:=ball_subset_ball (min_le_left _ _)
    refine ⟨W,K,r,θ,α,D,m,ℓ,ν,A,A₁,fun _ hz=>hz.2.2,pW,Kc,Kv,KW,lt_min r₁p dpos,θp,αp,α₁,Dp,mp,ℓp,νp,Ap,A₁p,?_,?_⟩
    · intro ε he
      refine ⟨gEq he,fun z hz=>?_,slots ε he,bound ε he,(smooth ε he).mono rd,fun x hx=>?_,fun i=>actualGraph_local_Holder_mono_domain _ _ rr α D _ (holder ε he i),fun φ a b tt=>weak ε he φ a b (tt.trans rd)⟩
      · have ma:=metric ε he z hz
        exact ⟨ma.1,ma.2.1,ma.2.2.2.2.1,ma.2.2.2.2.2,ma.2.2.2.1.trans_lt (neg_neg_of_pos mTp),(coframe ε he z hz).2.2.2.2⟩
      · have hit:=graph ε he x (rd hx)
        exact ⟨hit.1,hit.2.2.2,(ballV (ball_subset_closedBall (rd hx))).2⟩
    · intro t tp
      obtain ⟨η,ep,et,price⟩:=small t tp
      exact ⟨η,⟨ep,et⟩,fun ε he x hx=>price ε he x (rr hx)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_uncut_extreme_end_pays_its_own_uniform_first_holder_slopes_and_true_weak_equation_on_every_prescribed_physical_angular_neighborhood
