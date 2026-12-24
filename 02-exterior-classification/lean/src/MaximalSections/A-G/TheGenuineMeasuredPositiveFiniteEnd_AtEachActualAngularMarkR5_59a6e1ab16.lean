import C30RTod5OneTrueOriginalPositiveFiniteWedgeAndItsAlreadyMeasuredOldRegularGraphProduceTheSameNativeJacobiLapseWithoutASuppliedSignedGraphR2
import C30RTod5TheTrueFiniteRegularWriterPaysItsActualMetricAndKillingColumnsAndItsOriginalBoostHasASmoothLocalRepresentativeR2
import C30RTod5TheSameActualFiniteHyperbolicMeridianNeedsNoExtraOrbitSmoothnessToProduceItsOwnOriginalRegularHeight
import C30RTod5OneGenuineRegularFiniteEndRoomGivesAnActualSmallHyperbolicMeridianAndItsFullRegularTrappedHalfBallR3
import C30RTod5TheSameOriginalOldFiniteMeridianUsesItsOwnRadiusAtEveryRegularPointToPayOnePhysicalGradientAndPressureBudget
import C30RTod5EveryGenuinelySmallActualFiniteMeridianEventHasItsOldDeepOrbitInTheVerySameRegularPositiveGraphReadR3
import C30RTod5TheSameMeasuredRegularFiniteFaceKeepsItsActualNegativeVerticalAndAllDiagonalPricesOnOneWholeOpenBall
import C30RTod5OneActualMovingEndWriterOfTheSameUncutOldSectionInheritsItsOwnMaximalEquationAndFutureNormalInAnyPositiveMetricUnitsR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric TopologicalSpace C30RSeatEnds ClassificationInput
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "A" => (ℝ×ℝ)
local notation "P" => (ℝ×A)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- Join the actual finite-end measurements on the genuine original
positive meridian of the same old solution. The regular graph now
comes from its own invertible radial meridian, and its reflected
half, pressure, weak equation, and physical lapse are not inputs. -/
theorem c30rTod5_one_fixed_physical_positive_gravity_end_reads_the_same_old_Jacobi_lapse_near_its_actual_corotating_angular_mark
    (N:RestActualOriginalPhysicalEndReceipt H τ)(one:N.a=1)(Qe:ActualNormalizedErnstPotentials H)
    {u:Q→ℝ}{k:OpenPartialHomeomorph Q V}
    (K:RestMassActualOneGraphNativeADMBook H τ N u k)(tag:K.hasNativeWindows)
    (e:OpenPartialHomeomorph Q (ℝ×C))(a:OpenPartialHomeomorph C A)(y:C)(ya:y∈a.source)
    (P₀:ℝ→C→C)(id₀:∀y,P₀ 0 y=y)(add:∀s t y,P₀ (s+t) y=P₀ s (P₀ t y))
    (h:ℝ×C→ℝ)(l κ β B μ ν d₀ m M₀:ℝ)
    (kp:0<κ)(βk:|β|≤κ)(B0:0≤B)(μp:0<μ)(νp:0<ν)(d₀p:0<d₀)(dl:d₀≤Real.exp (-l))(mp:0<m)(Mp:1≤M₀)
    (A₀:Set A)(Ao:IsOpen A₀)(Ay:a y∈A₀)(Aat:A₀⊆a.target)
    (X:E→M)(Traw:E→E)(Oraw:Set E)(Oro:IsOpen Oraw)
    (Q₀:ℝ→Cov2)(U:Opens E):
    letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    let z:=c30rTod5ActualFiniteAngularFoot (a y)
    let Z:=actualAxisRepack.symm (0,z)
    let C₀:=c30rTod5CanonicalTravelSlots
    let R:=c30rTod6PhysicalNullRelabel μ ν
    let Y:=X∘R
    let G:=fun s=>actualCoordinatePull R (Q₀ s)
    let S:=restMassActualOriginalGraphSection H τ N u
    let t:=fun p:P=>β*h (-Real.log p.1,a.symm p.2)
    let q:=fun p:P=>e.symm (-Real.log p.1,P₀ (-h (-Real.log p.1,a.symm p.2)) (a.symm p.2))
    let J:=fun p:P=>C₀.symm (p.1*Real.sinh (t p),p.1*Real.cosh (t p),p.2)
    let D₀:=Ioo (0:ℝ) d₀×ˢA₀
    let QO:=fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)
    let ζ:=fun p:ℝ×C=>P₀ (u (e.symm p)) p.2
    R Z∈Oraw→
    C30RTod6ClosedRegularWedge Q₀ QO μ ν Z U→
    c30rTod6NativeFullCoefficientChamber Q₀ Z U→
    (∀s∈Icc (0:ℝ) 1,actualGraphFaceMetricPull (Q₀ s)=Q₀ s)→
    ContDiffOn ℝ ∞ Traw Oraw→(∀w∈Oraw,Traw w 0=β*w 0 ∧ Traw w 1= -(β*w 1))→
    (∀w∈Oraw,0<w 0→0<w 1→ContMDiffAt NativeSpaceTimeModel STModel ∞ X w ∧ X w∈H.outside ∧
      mfderiv NativeSpaceTimeModel STModel X w (Traw w)=H.T (X w))→
    ContMDiff CutModel RModel ∞ u→ContMDiff CutModel STModel ∞ S→
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H u q))→
    (∀q:Q,∀v:TangentSpace CutModel q,let w:=mfderiv CutModel STModel S q v;0≤H.g (S q) w w)→
    ContDiffOn ℝ ∞ t D₀→(∀s>l,∀y,|h (s,y)|≤B)→
    (∀s>l,∀y,h (s,P₀ (u (e.symm (s,y))) y)=u (e.symm (s,y)))→
    (∀p∈D₀,Y (J p)=S (q p))→
    (∀y∈A₀,∀ε∈Ioo (0:ℝ) d₀,
      let v:=fun x:V=>t (ε*x 0,(y.1+ε*x 1,y.2+ε*x 2))/κ
      let j:=actualGraphTiltedRepackImmersion v (endUnitAxis 0)
      let p:=actualGraphVerticalPhysicalSlope v
      let g:=c30rTod6OriginalPhysicalPositiveZoom X H.g μ ν κ ε y
      IsUnit (g j).det ∧ (g j).transpose=g j ∧
      (∃I:E≃L[ℝ]E,∀a b,chartB g j a b=graphMinkowskiPair (I a) (I b)) ∧
      0<stationaryGraphPressure g p j ∧ m≤graphActualClockSquare g (axisRead 0) j ∧
      chartB g j (eAxis 0) (eAxis 0)<0 ∧
      -chartB g j (stationaryGraphNormalCoord g p j) (graphActualTemporalObserver g (axisRead 0) j)≤M₀)→
    ∀ε>0,∃O:Set C,IsOpen O ∧ y∈O ∧ ∃δ>0,∀p∈e.target,
      ζ p∈O→Real.exp (-p.1)<δ→|K.N (e.symm p)|<ε:=by
  classical
  letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  intro z Z C₀ R Y G S t q J D₀ QO ζ Zraw wedge native rev Trs Trl raw us Ss max law tS hb fw event measured
  have p₁:(1:ℝ)∈Icc (0:ℝ) 1:=by constructor <;> norm_num
  have dataW:=wedge
  obtain ⟨W,ZW,Wsub,js,data⟩:=dataW
  have gs:∀i j:Ix4,ContDiffOn ℝ ∞ (fun x=>G 1 x i j) W:=
    c30rTod5_the_actual_closed_parameter_clock_keeps_the_same_signed_spacetime_smoothness_on_its_fixed_physical_fiber
      G W (Real.pi/2) 1 (by simp [c30rTod6ClosedPhysicalClock,Real.sin_pi_div_two]) js
  let T₀:=fun p:E=>c30rTod6TrueRegularBoostField β ((Traw (R p)) 2,(Traw (R p)) 3) p
  have tt:=c30rTod5_the_actual_regular_finite_writer_has_its_own_physical_tensor_and_full_original_Killing_derivative_after_the_same_null_relabel
    (H:=H) X Traw Oraw μ ν β Trs Trl raw
  obtain ⟨T,Tsm,Tleg,O,Oo,ZO,Orawsub,Tread⟩:=
    c30rTod5_the_true_local_finite_stationary_vector_has_one_smooth_representative_with_identical_boost_legs_globally
      T₀ (R ⁻¹' Oraw) (Oro.preimage R.continuous) Z Zraw β tt.1 (fun x _=>tt.2.1 x)
  let W₀:Opens E:=⟨W∩O,W.isOpen.inter Oo⟩
  have Z₀:Z∈W₀:=⟨ZW,ZO⟩
  have G00:(G 1 Z) 0 0<0:=((data 1 p₁).2 Z ZW).2.1
  obtain ⟨D,Dp,b,bp,Amax,Ap,Wsmall,prices⟩:=
    c30rTod5_the_same_true_regular_finite_metric_at_its_own_face_pays_uniform_vertical_and_diagonal_prices_on_one_actual_open_ball
      (G 1) W₀ W₀.isOpen Z Z₀ (fun i=>(gs i i).continuousOn.mono inter_subset_left) G00
  let H₀:=|β| * B
  have H0:0≤H₀:=mul_nonneg (abs_nonneg _) B0
  have zeq:C₀.symm (0,0,a y)=Z:=by
    apply C₀.injective
    rw [C₀.apply_symm_apply]
    change ((0,0,a y):ℝ×ℝ×A)=(0,z 0,(z 1,z 2))
    ext <;> simp [z,c30rTod5ActualFiniteAngularFoot,endUnitAxis]
  have merZ:C₀.symm (0,0,a y)∈ball Z D:=zeq.symm ▸ mem_ball_self Dp
  obtain ⟨Oa,Oao,yaO,Oas,δ,δp,δd,small⟩:=
    c30rTod5_one_actual_regular_spacetime_open_at_its_finite_angular_axis_contains_all_small_original_hyperbolic_meridians_at_bounded_boost
      (ball Z D) isOpen_ball A₀ Ao (a y) Ay merZ d₀ H₀ d₀p
  let D₁:=Ioo (0:ℝ) δ×ˢOa
  let D₂:=Ioo (0:ℝ) (δ/2)×ˢOa
  have inside:D₁⊆D₀:=fun _ hx=>⟨⟨hx.1.1,hx.1.2.trans δd⟩,Oas hx.2⟩
  have tS₁:=tS.mono inside
  have deep(p:P)(hp:p∈D₁):l< -Real.log p.1:=by
    have le:=Real.log_lt_log hp.1.1 (hp.1.2.trans (δd.trans_le dl))
    rw [Real.log_exp] at le
    linarith
  have ht(p:P)(hp:p∈D₁):|t p|≤H₀:=by
    change |β*h (-Real.log p.1,a.symm p.2)|≤|β| * B
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _ (deep p hp) _) (abs_nonneg _)
  have ho(p:P)(hp:p∈D₁):|t p/κ|≤B:=by
    rw [abs_div,abs_of_pos kp]
    exact (div_le_iff₀ kp).mpr ((ht p hp).trans (by
      dsimp only [H₀]
      rw [mul_comm B κ]
      exact mul_le_mul_of_nonneg_right βk B0))
  have smallJ(p:P)(hp:p∈D₁):J p∈ball Z D:=small p.1 hp.1 p.2 hp.2 (t p) (ht p hp)
  let Pos:Set E:=(ball Z D∩{x:E|0<R x 0})∩{x:E|0<R x 1}
  let Wp:Opens E:=⟨Pos,(isOpen_ball.inter (isOpen_lt continuous_const ((axisRead 0).continuous.comp R.continuous))).inter
      (isOpen_lt continuous_const ((axisRead 1).continuous.comp R.continuous))⟩
  have Jp(p:P)(hp:p∈D₁):J p∈Wp:=by
    have H0':R (J p) 0=μ*p.1*Real.exp (t p):=by
      simp [R,J,C₀,c30rTod6PhysicalNullRelabel,c30rTod5CanonicalTravelSlots,axisRead,eAxis,
        ContinuousLinearMap.smulRight_apply,Real.sinh_eq,Real.cosh_eq]
      ring
    have H1':R (J p) 1=ν*p.1*Real.exp (-(t p)):=by
      simp [R,J,C₀,c30rTod6PhysicalNullRelabel,c30rTod5CanonicalTravelSlots,axisRead,eAxis,
        ContinuousLinearMap.smulRight_apply,Real.sinh_eq,Real.cosh_eq]
      ring
    refine ⟨⟨smallJ p hp,?_⟩,?_⟩
    · change 0<R (J p) 0
      rw [H0'];exact mul_pos (mul_pos μp hp.1.1) (Real.exp_pos _)
    · change 0<R (J p) 1
      rw [H1'];exact mul_pos (mul_pos νp hp.1.1) (Real.exp_pos _)
  have oldpw(x:E)(hx:x∈Wp):x∈W₀:=Wsmall hx.1.1
  have phys(x:E)(hx:x∈Wp):
      ContMDiffAt NativeSpaceTimeModel STModel ∞ Y x ∧ Y x∈H.outside ∧
      G 1 x=restMassActualNativeSpacetimeTensorPull Y H.g x ∧
      mfderiv NativeSpaceTimeModel STModel Y x (T x)=H.T (Y x):=by
    obtain ⟨sm,inside,pull,push⟩:=tt.2.2 x (Orawsub (oldpw x hx).2) hx.1.2 hx.2
    have g: G 1 x=actualCoordinatePull R (restMassActualNativeSpacetimeTensorPull X H.g) x:=by
      have g:=((data 1 p₁).2 x (oldpw x hx).1).2.2.2.2.2 hx.1.2 hx.2
      change G 1 x=actualCoordinatePull R (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe 1)) x at g
      rwa [c30rSharpIdentityAtOriginalParameter Qe] at g
    exact ⟨sm,inside,g.trans pull,(Tread (oldpw x hx).2).symm ▸ push⟩
  have ax(x:E):chartB (G 1) x (C₀.symm (1,0,0)) (C₀.symm (1,0,0))=G 1 x 0 0:=by
    have c:C₀.symm (1,0,0)=eAxis 0:=by
      apply C₀.injective
      rw [C₀.apply_symm_apply]
      ext <;> simp [C₀,c30rTod5CanonicalTravelSlots,eAxis]
    rw [c,chartB_eval]
    simp [eAxis]
  obtain ⟨ρ,w,ρs,ws,inverse,vS,realEvent⟩:=
    c30rTod5_the_same_actual_finite_hyperbolic_meridian_recovers_its_corotating_orbit_smoothness_from_the_real_spacetime_event_and_builds_its_regular_height
      N u Y (G 1) q Oa Oao δ H₀ δp H0 t tS₁ ht Ss (fun p hp=>(phys (J p) (Jp p hp)).1)
      (fun p hp=>event p (inside hp)) (fun p hp=>(phys (J p) (Jp p hp)).2.2.1)
      (fun q _ v=>law _ v) (fun p hp=> (ax (J p)).symm ▸ ((data 1 p₁).2 _ (oldpw _ (Jp p hp)).1).2.1)
  let R₀:=c30rTod5ActualRegularOldFiniteSpatialSlots
  let v:=w∘R₀
  let j:=actualGraphTiltedRepackImmersion v
  let q₀:=fun x:V=>let p:=R₀ x;q (ρ p,p.2)
  let kv:=1-Real.exp (-2*H₀)
  have kn:0≤kv:=sub_nonneg.mpr ((Real.exp_le_exp.mpr (by linarith [H0])).trans_eq Real.exp_zero)
  have kt:kv<1:=sub_lt_self _ (Real.exp_pos _)
  obtain ⟨d,dp,dlt,Dreg⟩:=
    c30rTod5_the_true_regular_finite_ball_lies_in_its_own_angular_product_and_full_signed_receiver_for_every_subnull_trapped_height
      (ball Z D) isOpen_ball Oa Oao (a y) yaO (mem_ball_self Dp) (Real.exp (-l)) δ kv (Real.exp_pos _) δp kt.le
  let Vp:Opens V:=⟨ball z d∩actualGraphFaceHalf,isOpen_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0))⟩
  have readR(x:V)(hx:x∈Vp):R₀ x∈D₂:=(Dreg x hx.1 hx.2).1
  have sphere(x:V)(hx:x∈Vp):j x=J (ρ (R₀ x),(R₀ x).2):=by
    have i:=inverse (R₀ x) (readR x hx)
    apply C₀.injective
    change (w (R₀ x),(R₀ x).1,(R₀ x).2)=C₀ (C₀.symm (_ ,_ ,_))
    rw [C₀.apply_symm_apply,i.2.2.1,i.2.1]
  have jw:MapsTo j Vp Wp:=fun x hx=>by rw [sphere x hx];exact Jp _ (inverse _ (readR x hx)).1
  let B₀:=restMassActualNativeSpacetimeTensorPull X H.g
  have reg(x:V)(hx:x∈Vp):
      G 1 (j x)=actualCoordinatePull R B₀ (j x) :=by
    have f:=((data 1 p₁).2 _ (oldpw _ (jw hx)).1).2.2.2.2.2 (jw hx).1.2 (jw hx).2
    change G 1 (j x)=actualCoordinatePull R (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe 1)) (j x) at f
    rwa [c30rSharpIdentityAtOriginalParameter Qe] at f
  obtain ⟨L,m₁,m₁p,budget⟩:=
    c30rTod5_the_same_positive_old_regular_meridian_keeps_one_pressure_and_first_derivative_budget_after_centering_at_each_actual_original_radius
      Qe X B₀ t ρ w Oa Oao Vp δ κ μ ν B m M₀ Amax b kv kp mp Mp Ap bp tS₁ ws
      (fun p hp=>let x:=inverse p hp;⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2⟩) readR
      (by
        intro x hx
        have p:=inverse _ (readR x hx)
        have val:=jw hx
        have q:=((data 1 p₁).2 _ (oldpw _ val).1)
        have c:=prices _ val.1.1
        change |t (ρ (R₀ x),(R₀ x).2)/κ|≤B ∧
          ContMDiffAt NativeSpaceTimeModel STModel ∞ X (R (j x)) ∧
          B₀ (R (j x))=restMassActualNativeSpacetimeTensorPull X H.g (R (j x)) ∧
          IsUnit (actualCoordinatePull R B₀ (j x)).det ∧
          (actualCoordinatePull R B₀ (j x)).transpose=actualCoordinatePull R B₀ (j x) ∧
          b^2≤ -(actualCoordinatePull R B₀ (j x)) 0 0 ∧
          ∀i:Ix4,|(actualCoordinatePull R B₀ (j x)) i i|≤Amax
        rw [←reg x hx]
        exact ⟨ho _ p.1,(raw _ (Orawsub (oldpw _ val).2) val.1.2 val.2).1,rfl,
          isUnit_iff_ne_zero.mpr q.1.ne,q.2.2.2.1,c.1,c.2⟩)
      (by
        intro x hx
        have rr:=inverse (R₀ x) (readR x hx)
        exact measured _ (Oas rr.1.2) (ρ (R₀ x)) ⟨rr.1.1.1,rr.1.1.2.trans δd⟩)
  have vsp:ContDiffOn ℝ ∞ v Vp:=vS.mono readR
  let Y₁:E→H.actualOutsideOpen:=fun x=>if hx:Y x∈H.outside then ⟨Y x,hx⟩ else N.product (u (q₀ z),q₀ z)
  let Y₂:=fun x:E=>(Y₁ x).val
  have lit:EqOn Y₂ Y Wp:=fun x hx=>by simp only [Y₂,Y₁,dif_pos (phys x hx).2.1]
  have same(x:E)(hx:x∈Wp):Y₂=ᶠ[𝓝 x]Y:=(Wp.isOpen.eventually_mem hx).mono (fun z hz=>lit hz)
  have Ys:ContMDiffOn NativeSpaceTimeModel STModel ∞ Y₁ Wp:=fun x hx=>
    ((ContMDiffAt.subtypeVal_comp_iff (I:=NativeSpaceTimeModel) (I':=STModel) H.actualOutsideOpen Y₁ x).mp
      ((phys x hx).1.congr_of_eventuallyEq (same x hx))).contMDiffWithinAt
  have raw₁:EqOn (G 1) (fun x=>((1:ℝ)^2) • restMassActualNativeSpacetimeTensorPull Y₂ H.g x) Wp:=by
    intro x hx
    simp only [one_pow,one_smul]
    have d:=((phys x hx).1.mdifferentiableAt (by simp)).hasMFDerivAt
    have jd:mfderiv NativeSpaceTimeModel STModel Y₂ x=mfderiv NativeSpaceTimeModel STModel Y x:=(d.congr_of_eventuallyEq (same x hx)).mfderiv
    rw [(phys x hx).2.2.1]
    ext i j
    change H.g (Y x) (mfderiv NativeSpaceTimeModel STModel Y x (eAxis i)) (mfderiv NativeSpaceTimeModel STModel Y x (eAxis j))=
      H.g (Y₂ x) (mfderiv NativeSpaceTimeModel STModel Y₂ x (eAxis i)) (mfderiv NativeSpaceTimeModel STModel Y₂ x (eAxis j))
    rw [jd,lit hx]
  have seen(x:V)(hx:x∈Vp):∃q:Q,Y₁ (j x)=N.product (u q,q):=
    ⟨q₀ x,Subtype.ext ((lit (jw hx)).trans (realEvent x (readR x hx)))⟩
  have GD(x:E)(hx:x∈Wp):(G 1 x).det<0:=((data 1 p₁).2 x (oldpw x hx).1).1
  have GY(x:E)(hx:x∈Wp):(G 1 x).transpose=G 1 x:=((data 1 p₁).2 x (oldpw x hx).1).2.2.2.1
  have pos(x:V)(hx:x∈Vp)(a:E)(ha:chartB (G 1) (j x) a a<0)
      (b:E)(hb:chartB (G 1) (j x) a b=0)(bn:b≠0):0<chartB (G 1) (j x) b b:=by
    obtain ⟨I,ir⟩:=((data 1 p₁).2 _ (oldpw _ (jw hx)).1).2.2.2.2.1
    have eq(c d:E):chartB (G 1) (j x) c d=graphMinkowskiPair (I c) (I d):=calc
      chartB (G 1) (j x) c d=actualFillingPair4 (G 1 (j x)) c d := by
        rw [chartB_eval,actualFillingPair4,Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        have sw:G 1 (j x) k i=G 1 (j x) i k:=
          congrArg (fun B:Matrix Ix4 Ix4 ℝ=>B i k) (GY _ (jw hx))
        rw [sw]
        ring
      _ = graphMinkowskiPair (I c) (I d) := ir c d
    by_contra! no
    have bysym:chartB (G 1) (j x) b a=chartB (G 1) (j x) a b:=
      c30rLead14_written_symm_of_same_matrix _ _ _ _
        (fun i k=>(congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M i k) (GY _ (jw hx))).symm)
    have nz:I b≠0:=fun h=>bn (I.injective (h.trans I.map_zero.symm))
    have r:=c30rLead14_minkowski_causal_perp_written (I b) (I a) nz (eq b b ▸ no) (eq b a ▸ bysym.trans hb)
    rw [←eq a a] at r
    exact ha.not_ge r
  have tv(x:V)(hx:x∈Vp):chartB (G 1) (j x) (eAxis 0) (eAxis 0)<0:=by
    rw [chartB_eval]
    simpa [eAxis] using ((data 1 p₁).2 _ (oldpw _ (jw hx)).1).2.1
  obtain ⟨ns,pay⟩:=
    c30rTod5_the_true_original_event_of_the_same_uncut_old_maximal_section_pays_its_own_smooth_normal_and_zero_gauge_in_any_actual_moving_writer
      N Qe u Y₁ (G 1) v 1 one_pos Vp Wp Vp.isOpen Wp.isOpen us max Ys vsp jw seen raw₁
      (fun i j=>(gs i j).mono (fun _ h=>(oldpw _ h).1)) (fun x hx=>(GD x hx).ne) GY pos tv
  let θ:=fun p:ℝ×C=>if l<p.1 then β*u (e.symm p) else 0
  have rd:=c30rTod5_the_actual_small_regular_meridian_event_recovers_its_old_deep_logarithmic_point_and_its_same_positive_radius_inverse
    e a P₀ id₀ add u h β δ l d H₀ δp dlt H0 ρ w Oa y fw
    (fun p hp=>let r:=inverse p hp;⟨r.1,r.2.1,r.2.2.1,r.2.2.2.2.2⟩)
    (fun x hx xp=>readR x ⟨hx,xp⟩)
    (fun p _ hp=>by
      rw [←fw p.1 hp p.2,abs_mul]
      exact mul_le_mul_of_nonneg_left (hb p.1 hp _) (abs_nonneg _))
  have measuredSigned(x:V)(hx:x∈Vp):‖fderiv ℝ v x‖≤(L:ℝ) ∧
      m₁≤stationaryGraphPressure (G 1) (actualGraphVerticalPhysicalSlope v) (j x) ∧ |v x|≤kv*x 0:=by
    obtain ⟨dv,pr,ht⟩:=budget x hx
    refine ⟨dv,?_,ht⟩
    rw [stationaryGraphPressure,reg x hx]
    exact pr
  exact c30rTod5_the_genuine_positive_finite_wedge_and_its_own_old_regular_graph_pay_one_true_local_native_Jacobi_trace_without_a_supplied_signed_section
    N one K tag e a ζ θ β H₀ y ya Y q₀ Q₀ QO T U μ ν μp νp v d kv m₁ dp kn kt m₁p L
    wedge native rev Tsm.contDiffOn (fun x _=>Tleg x) vsp measuredSigned
    (fun x hx=>⟨(pay x hx).2.2.1,(pay x hx).2.2.2.1⟩) us Ss
    (fun x hx xp=>let h:=phys (j x) (jw (show x∈Vp from ⟨hx,xp⟩))
      ⟨h.1,realEvent x (readR x ⟨hx,xp⟩),h.2.2.1,h.2.2.2⟩) rd.1
    (fun p pe py pr=>(rd.2 p pe py pr).2.2.2.1)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_fixed_physical_positive_gravity_end_reads_the_same_old_Jacobi_lapse_near_its_actual_corotating_angular_mark
