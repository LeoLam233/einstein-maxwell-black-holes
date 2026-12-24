import C30RTod5TheActualNonstationaryRindlerRectanglePaysTheSameOldGraphItsOriginalCentralTimeAngleWithoutAnyBoundarySlopeR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

private theorem c30rTod5_the_fixed_extreme_weight_and_angle_extension_keep_its_same_actual_normal_chart_in_the_interior
    (f v F V₀:V→ℝ)(x:V)(a b C L:ℝ)(K:Set V)(kx:x∈interior K)
    (ef:EqOn F f K)(ev:EqOn V₀ v K)
    (R:C30RLead14OriginalWeightChart f v x a b C L):
    Nonempty (C30RLead14OriginalWeightChart F V₀ x a b C L):=by
  have h:∀ᶠ y in 𝓝 R.x,R.chart y∈interior K:=R.continuous.tendsto.eventually
    (isOpen_interior.mem_nhds (by rw [R.atPoint];exact kx))
  obtain ⟨U,sub,Uo,xU⟩:=mem_nhds_iff.mp ((R.Uo.eventually_mem R.xU).and h)
  have inc:U⊆R.U:=fun y hy=>(sub hy).1
  exact ⟨{
    U:=U,Uo:=Uo,x:=R.x,xU:=xU,chart:=R.chart,atPoint:=R.atPoint,continuous:=R.continuous,
    G:=R.G,σ:=R.σ,j:=R.j,n:=R.n,W:=R.W,Wo:=R.Wo,jW:=fun y h=>R.jW (inc h),
    smoothG:=R.smoothG,smoothBil:=R.smoothBil,nondet:=R.nondet,
    smoothClock:=R.smoothClock,isTemporal:=R.isTemporal,jSmooth:=R.jSmooth.mono inc,
    nSmooth:=R.nSmooth.mono inc,hPositive:=R.hPositive,hNondet:=fun y h=>R.hNondet y (inc h),
    metricNear:=R.metricNear,geom:=fun y h=>R.geom y (inc h),frame:=R.frame,
    lorentz:=R.lorentz,symm:=R.symm,future:=R.future,reserve:=R.reserve,
    clock:=fun y h=>(ef (interior_subset (sub h).2)).trans (R.clock (inc h)),
    angle:=fun y h=>(ev (interior_subset (sub h).2)).trans (R.angle (inc h))
  }⟩

/-- A small fixed positive-height offset, rather than the fixed
unit offset of the nondegenerate logarithmic room, gives the genuine
extreme comparison on its own buffered physical graph. The actual
ambient clock can use any measured fixed positive aperture. No
normal or slope is imposed on the artificial compact boundary. -/
theorem c30rTod5_the_same_genuine_small_extreme_maximal_roof_pays_its_central_time_angle_in_its_own_fixed_positive_pressure_window
    (a b C L B δ:ℝ)(a0:0≤a)(b0:0≤b)(C0:0≤C)(Lp:0<L)(δp:0<δ)(δB:δ≤B):
    ∃M≥1,∀(G:Cov2)(φ:E→ℝ)(U K:Set V)(W:Set E)(h:V→ℝ)(n:V→E)(P:V→V),
      let j:=actualGraphTiltedRepackImmersion h
      IsOpen U→IsOpen W→IsCompact K→K⊆U→
      Continuous P→(∀y,P y∈K)→EqOn P id K→
      (∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) W)→
      (∀z∈W,IsUnit (G z).det)→(∀z∈W,(G z).transpose=G z)→
      (∀z∈W,∃I:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (I u) (I v))→
      ContDiffOn ℝ 3 φ W→(∀z∈W,0<graphActualClockSquare G φ z)→
      ContDiffOn ℝ ∞ h U→ContDiffOn ℝ ∞ n U→MapsTo j U W→
      (∀x∈U,chartB G (j x) (n x) (n x)= -1 ∧
       (∀r,chartB G (j x) (n x) (fderiv ℝ j x r)=0) ∧ actualGraphImmersionMaximalGauge G j n x=0 ∧
       chartB G (j x) (eAxis 0) (eAxis 0)<0 ∧ chartB G (j x) (n x) (eAxis 0)<0 ∧
       0<fderiv ℝ φ (j x) (eAxis 0))→
      (∀x∈K,C30RLead14OriginalWeightedReserve G φ (j x) a b C L)→
      (∀x∈K,φ (j x)≤B)→(∀x∈K\interior K,φ (j x)≤0)→
      ∀x∈K,δ≤φ (j x)→fderiv ℝ φ (j x)=axisRead 0→
        -chartB G (j x) (n x) (graphActualTemporalObserver G (axisRead 0) (j x))≤M:=by
  let A:=(3/32:ℝ)*(L^((1/2):ℝ))^2
  have Ap:0<A:=mul_pos (by norm_num) (sq_pos_of_pos (Real.rpow_pos_of_pos Lp _))
  let D:=c30rLead14OriginalWeightedConstant a b C L*(B^2+B)
  have Bp:0<B:=δp.trans_le δB
  have D0:0≤D:=mul_nonneg
    (c30rLead14_original_graph_universal_weight_constant_nonnegative a b C L a0 b0 C0 Lp)
    (add_nonneg (sq_nonneg _) Bp.le)
  let μ:=8+(D+1)/A
  have mp:8≤μ:=le_add_of_nonneg_right (div_nonneg (add_nonneg D0 zero_le_one) Ap.le)
  have h:D<(3/32:ℝ)*μ*(L^((1/2):ℝ))^2:=by
    have e:(3/32:ℝ)*μ*(L^((1/2):ℝ))^2=A*μ:=by dsimp only [A];ring
    rw [e,show A*μ=8*A+D+1 by dsimp only [μ];field_simp [Ap.ne'] <;> ring]
    linarith only [Ap]
  let M:=Real.exp (Real.log (max 2 1)+μ*(Real.log B-Real.log δ))
  have M1:1≤M:=Real.one_le_exp (add_nonneg (Real.log_nonneg (le_max_right _ _))
    (mul_nonneg ((by norm_num:0≤(8:ℝ)).trans mp) (sub_nonneg.mpr (Real.log_le_log δp δB))))
  refine ⟨M,M1,?_⟩
  intro G φ U K W roof n P j Uo Wo Kc KU Pc PK fix gC gD gS lor φS φT hs ns jW actual reserve upper side x xK xδ dφ
  let v:=actualWrittenGraphAngle G j n (graphActualTemporalObserver G φ∘j)
  obtain ⟨vc,native⟩:=
    c30rTod5_the_same_transported_maximal_normal_produces_the_actual_local_nonstationary_weighted_comparison_room_from_its_own_physical_positive_pressure
      G φ U W Uo Wo roof n gC gD gS lor φS φT hs ns jW a b C L actual
  let f:=φ∘j
  have jc:ContinuousOn j U:=actualAxisRepack.symm.continuous.comp_continuousOn (hs.continuousOn.prodMk continuousOn_id)
  have fc:ContinuousOn f U:=φS.continuousOn.comp jc jW
  let F:=f∘P
  let V₀:=v∘P
  have FC:Continuous F:=continuousOn_univ.mp (fc.comp Pc.continuousOn (fun y _=>KU (PK y)))
  have VC:Continuous V₀:=continuousOn_univ.mp (vc.comp Pc.continuousOn (fun y _=>KU (PK y)))
  have ef:EqOn F f K:=fun y h=>congrArg f (fix h)
  have ev:EqOn V₀ v K:=fun y h=>congrArg v (fix h)
  have chart(y:V)(hy:y∈interior K)(_:0<F y):Nonempty (C30RLead14OriginalWeightChart F V₀ y a b C L):=by
    have inK:=interior_subset hy
    obtain ⟨N⟩:=(native y (KU inK)).2 (reserve y inK)
    exact c30rTod5_the_fixed_extreme_weight_and_angle_extension_keep_its_same_actual_normal_chart_in_the_interior
      f v F V₀ y a b C L K hy ef ev N
  have sides(y:V)(hy:y∈K\interior K)(hp:0<F y):V₀ y≤1:=by
    have yl:=ef hy.1
    change F y=φ (j y) at yl
    exact False.elim ((yl ▸ hp).not_ge (side y hy))
  have upper'(y:V)(hy:y∈K):F y≤B:=(ef hy).trans_le (upper y hy)
  have xδ':δ≤F x:= (ef xK).symm ▸ xδ
  have v1(y:V):1≤V₀ y:=(native (P y) (KU (PK y))).1
  have aV:c30rLead14OriginalWeightedConstant a b C L*(B^2+B)< (3/32)*μ*(L^((1/2):ℝ))^2:=h
  have out:=c30rTod5_the_true_maximal_section_reuses_its_own_physical_boundary_angle_on_any_retained_compact_piece
    K Kc F V₀ FC VC.continuousOn a b C L B μ δ 1 a0 b0 C0 Lp mp δp le_rfl aV upper' v1 sides chart x xK xδ'
  have vx:v x≤M:=(ev xK) ▸ out
  have cov:graphActualClockCovector φ (j x)=graphActualClockCovector (axisRead 0) (j x):=by
    funext i
    change fderiv ℝ φ (j x) (eAxis i)=fderiv ℝ (axisRead 0) (j x) (eAxis i)
    rw [dφ,(axisRead 0).fderiv]
  have obs:graphActualTemporalObserver G φ (j x)=graphActualTemporalObserver G (axisRead 0) (j x):=by
    unfold graphActualTemporalObserver graphActualClockSquare graphActualClockGradient
    rw [cov]
  change -chartB G (j x) (n x) (graphActualTemporalObserver G φ (j x))≤M at vx
  simpa only [obs] using vx

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_genuine_small_extreme_maximal_roof_pays_its_central_time_angle_in_its_own_fixed_positive_pressure_window
