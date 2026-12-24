import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_SCALE_PRICE_FROM_SAME_ERNST_ROWS_R2
import TOD4_TOD5_GRAPH_ACTUAL_ORIGINAL_UNIT_ERNST_PRESSURE_GEOMETRY_AND_SHIFT_R2
import integration_tod3.RestActualQuantitativeErnstMassDilation
import integration_tod3.PairedFluxActualOriginalUnitErnstFourPrices
import integration_tod3.PairedFluxActualOuterSameUnitPCRate
import integration_tod3.PairedFluxActualOuterLambdaLogRadialPrice
import integration_tod3.RestActualOriginalOrbitThetaTail
import integration_tod3.RestActualGraphPhysicalShiftPrices
import integration_tod3.SpinActualOuterMixedHeightLogBudget
import integration_tod3.RestActualTheOneUnscaledOriginalADMReceiptProvesAllTrueComplexErnstAndMaxwellZerothAndFirstLogarithmicRemaindersWithoutAnIndependentFullChartTwist

/-! The improved logarithmic price for the §7 physical graph coefficient
is stronger than boundedness of the normalized annular pressure.
Read that price on the true original Ernst/Maxwell profile, and return
it to the unscaled harmonic Cartesian labels of the original cut.
The dilation in the proof changes only the argument of a scalar function. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 RestHarmonic RestNewton SwitchedFlux SpinEnd SpinClifford ChartCovariance StationaryRicci
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

private theorem actual_native_real_axis_under_dilation
    (u:SpaceModel→ℝ) (m:ℝ) (x:SpaceModel)
    (du:DifferentiableAt ℝ u (m • x)) :
    HasFDerivAt (fun y=>u (m • y)) (m • fderiv ℝ u (m • x)) x:=by
  have A:HasFDerivAt (fun y:SpaceModel=>m • y) (m • ContinuousLinearMap.id ℝ SpaceModel) x:=
    (hasFDerivAt_id (𝕜:=ℝ) x).const_smul m
  convert du.hasFDerivAt.comp x A using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp

private theorem actual_unit_reciprocal_pressure_owns_its_finite_first_rows
    (Er Φ:SpaceModel→ℂ) (β:ℂ) (x:SpaceModel) (A:ℝ) (A2:2≤A)
    (rx:4≤‖x‖) (small:A*(1+Real.log ‖x‖)≤‖x‖/4)
    (big:A^2+1≤‖x‖/4) (logSq:(1+Real.log ‖x‖)^2≤‖x‖)
    (Ed:DifferentiableAt ℝ Er x) (Φd:DifferentiableAt ℝ Φ x)
    (U0:actualWeakErnstU Er x≠0) (rows:ActualOuterErnstFourRealPrices Er Φ β A x) :
    let L:=fun y=>Real.sqrt (actualOuterSamePhysicalLamSquare Er Φ y)
    let m:=actualOuterSamePhysicalMassCeiling Er Φ
    let b:=fun y=>L y/(2*m y)
    let B:=2+12*A^2
    let C:=1+2*(((1+8*A^2)*A)+14*A^2)
    ‖x‖/2≤L x ∧ L x≤B*‖x‖ ∧ ‖x‖/2≤m x ∧ m x≤2*‖x‖ ∧
    DifferentiableAt ℝ L x ∧ DifferentiableAt ℝ b x ∧ (1/8:ℝ)≤b x ∧ b x≤B ∧
    ∀i:Ix3,|normCutSpatialPartial L x i|≤C ∧
      |normCutSpatialPartial b x i|≤(10*(6*A^2)^2+2*(6*A^2))*(1+Real.log ‖x‖)^2/‖x‖^2:=by
  intro L m b B C
  let r:=‖x‖
  let w:=1+Real.log r
  let p:=fun y=>(actualWeakErnstP Er y).re
  let v:=fun y=> -(actualWeakErnstP Er y).im
  let e:=fun y=>(actualWeakErnstC Er Φ y).re
  let j:=fun y=>(actualWeakErnstC Er Φ y).im
  let F:=actualOuterSamePhysicalLamSquare Er Φ
  have r1:1≤r:=le_trans (by norm_num) rx
  have r0:0<r:=zero_lt_one.trans_le r1
  have w1:1≤w:=by dsimp only [w]; linarith only [Real.log_nonneg r1]
  have wr:w≤r:=by dsimp only [w]; linarith only [Real.log_le_sub_one_of_pos r0]
  have A1:1≤A:=(by norm_num : (1:ℝ)≤2).trans A2
  have a0:0≤A:=zero_le_one.trans A1
  obtain ⟨pv,vv,ev,jv,axis⟩:=rows
  change |p x-r|≤A*w at pv
  have pBounds := abs_le.mp (pv.trans small)
  have pLo:(3/4:ℝ)*r≤p x:=by linarith only [pBounds.1]
  have pHi:p x≤(5/4:ℝ)*r:=by linarith only [pBounds.2]
  have eSq:(e x)^2≤A^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) ev 2
  have jSq:(j x)^2≤A^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) jv 2
  have ml:r/2≤m x:=by
    change r/2≤p x+1-((e x)^2+(j x)^2)/2
    linarith only [pLo,eSq,jSq,big]
  have mh:m x≤2*r:=by
    change p x+1-((e x)^2+(j x)^2)/2≤2*r
    linarith only [pHi,rx,sq_nonneg (e x),sq_nonneg (j x)]
  have FLo:(r/2)^2≤F x:=by
    change (r/2)^2≤(p x)^2+(v x)^2+(e x)^2+(j x)^2-1
    have p2:=pow_le_pow_left₀ (show 0≤(3/4:ℝ)*r by positivity) pLo 2
    have r2:=pow_le_pow_left₀ (show (0:ℝ)≤4 by norm_num) rx 2
    nlinarith only [p2,r2,sq_nonneg (v x),sq_nonneg (e x),sq_nonneg (j x)]
  have Fp:0<F x:=(sq_pos_of_pos (half_pos r0)).trans_le FLo
  have lc:r/2≤L x:=Real.le_sqrt_of_sq_le FLo
  have lp:0<L x:=(half_pos r0).trans_le lc
  have ueq:(actualWeakErnstU Er)=(fun y=>(2:ℝ)⁻¹ • ((1:ℂ)-Er y)):=by
    funext y
    unfold actualWeakErnstU
    rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,div_eq_mul_inv,mul_comm]
  have Ud:DifferentiableAt ℝ (actualWeakErnstU Er) x:=by rw [ueq];exact (Ed.const_sub (1:ℂ)).const_smul ((2:ℝ)⁻¹)
  have pd₀:DifferentiableAt ℝ (actualWeakErnstP Er) x:=(Ud.inv U0).sub_const 1
  have cd₀:DifferentiableAt ℝ (actualWeakErnstC Er Φ) x:=by
    change DifferentiableAt ℝ (fun z:SpaceModel => Φ z / actualWeakErnstU Er z) x
    have eq : (fun z : SpaceModel => Φ z / actualWeakErnstU Er z) = Φ * (actualWeakErnstU Er)⁻¹ := by
      funext z
      change Φ z / actualWeakErnstU Er z = Φ z * (actualWeakErnstU Er z)⁻¹
      rw [div_eq_mul_inv]
    rw [eq]
    exact Φd.mul (Ud.inv U0)
  have pd:DifferentiableAt ℝ p x:=Complex.reCLM.differentiableAt.comp x pd₀
  have vd:DifferentiableAt ℝ v x:=(Complex.imCLM.differentiableAt.comp x pd₀).neg
  have ed:DifferentiableAt ℝ e x:=Complex.reCLM.differentiableAt.comp x cd₀
  have jd:DifferentiableAt ℝ j x:=Complex.imCLM.differentiableAt.comp x cd₀
  have fs:DifferentiableAt ℝ F x:=((((pd.pow 2).add (vd.pow 2)).add (ed.pow 2)).add (jd.pow 2)).sub_const 1
  have ms:DifferentiableAt ℝ m x:=by
    have square : DifferentiableAt ℝ (fun z:SpaceModel=> e z^2+j z^2) x := (ed.pow 2).add (jd.pow 2)
    have half : DifferentiableAt ℝ (fun z:SpaceModel=>(e z^2+j z^2)/2) x := by
      have eq : (fun z : SpaceModel => (e z^2+j z^2)/2) = (fun z => (2:ℝ)⁻¹*(e z^2+j z^2)) := by
        funext z
        rw [div_eq_mul_inv,mul_comm]
      rw [eq]
      exact square.const_mul ((2:ℝ)⁻¹)
    change DifferentiableAt ℝ (fun z:SpaceModel => p z+1-(e z^2+j z^2)/2) x
    exact (pd.add_const 1).sub half
  have Ld:DifferentiableAt ℝ L x:=(Real.hasDerivAt_sqrt Fp.ne').differentiableAt.comp x fs
  have mp:0<m x:=(half_pos r0).trans_le ml
  have bd:DifferentiableAt ℝ b x:=by
    let den : SpaceModel → ℝ := fun z => 2*m z
    have dd : DifferentiableAt ℝ den x := ms.const_mul (2:ℝ)
    have dn : den x ≠ 0 := by
      change 2 * m x ≠ 0
      exact mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) mp.ne'
    have eq : b = L * den⁻¹ := by
      funext z
      change L z / (2*m z) = L z * (2*m z)⁻¹
      rw [div_eq_mul_inv]
    rw [eq]
    exact Ld.mul (dd.inv dn)
  have sq:(fun y=>(L y)^2)=ᶠ[𝓝 x](fun y=>p y^2+(v y^2+e y^2+j y^2-1)):=by
    filter_upwards [fs.continuousAt (lt_mem_nhds Fp)] with y fy
    change (Real.sqrt (F y))^2=_
    rw [Real.sq_sqrt fy.le]
    unfold F actualOuterSamePhysicalLamSquare
    ring
  have nv (i:Ix3):|x i/r|≤1:=by
    rw [abs_div,abs_of_pos r0]
    exact (div_le_one r0).2 (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i)
  have pj (i:Ix3):|normCutSpatialPartial p x i|≤A:=by
    have a:(A*w)/r≤1/4:=(div_le_iff₀ r0).2 (small.trans_eq (by ring))
    have b:|normCutSpatialPartial p x i-x i/r|≤A*w/r:=(axis i).1
    calc
      _≤|normCutSpatialPartial p x i-x i/r|+|x i/r|:=by
        simpa only [sub_add_cancel] using abs_add_le (normCutSpatialPartial p x i-x i/r) (x i/r)
      _≤1/4+1:=add_le_add (b.trans a) (nv i)
      _≤A:=by linarith only [A2]
  have meq : m = (fun z => p z+(1-(e z^2+j z^2)/2)) := by
    funext z
    change p z+1-(e z^2+j z^2)/2 = _
    ring
  have radialPrice(i:Ix3): |m x-L x|≤12*A^2 ∧ (1/8:ℝ)≤b x ∧
      |normCutSpatialPartial b x i|≤(10*(6*A^2)^2+2*(6*A^2))*w^2/r^2:=by
    have bound := actualOuter_original_scale_and_sigma_prices_from_same_Ernst_first_rows L p v e j x i r w A
      r1 w1 logSq A1 Ld pd vd ed jd lc (by linarith only [pLo,r0]) vv ev jv (pj i)
      (axis i).2.1 (axis i).2.2.1 (axis i).2.2.2
      (by simpa only [meq] using ml) (by simpa only [meq] using mh) sq
    simpa only [b,meq] using bound
  -- The original four first rows also bound dΛ in every Cartesian slot.
  have diff (i:Ix3): L x*normCutSpatialPartial L x i=
      p x*normCutSpatialPartial p x i+v x*normCutSpatialPartial v x i+
      e x*normCutSpatialPartial e x i+j x*normCutSpatialPartial j x i:=by
    let D:=fun u:SpaceModel→ℝ=>normCutSpatialPartial u x i
    let V:=fun y=>v y^2+e y^2+j y^2-1
    let J:=fun y=>1-(e y^2+j y^2)/2
    obtain ⟨vD,jD,vj,_⟩:=actualOuter_native_sigma_corrections_read_same_Ernst_jets v e j x i vd ed jd
    obtain ⟨_,read,_⟩:=actualOuter_native_sigma_first_read_cancels_same_P2_jet
      L p V J x i lp (by linarith only [pLo,r0]) (by simpa only [meq,J] using mp) Ld pd vD jD sq
    change D L-D p=((p x-L x)*D p+D V/2)/L x at read
    rw [show D V=2*(v x*D v+e x*D e+j x*D j) from vj] at read
    field_simp [lp.ne'] at read
    dsimp only [D] at read
    linarith only [read]
  have xn (i:Ix3):|x i/r|≤1:=nv i
  have nx:∑ i:Ix3,(x i/r)^2=1:=by
    have h:∑ i:Ix3,(x i)^2=r^2:=by
      dsimp only [r]
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs,sq_abs]
    simp only [div_pow]
    change (∑ i:Ix3,(x i)^2/r^2)=1
    rw [←Finset.sum_div,h,div_self (pow_ne_zero _ r0.ne')]
  have sq0: L x^2=p x^2+v x^2+e x^2+j x^2-1:=by
    have h:=sq.self_of_nhds
    change L x^2=p x^2+(v x^2+e x^2+j x^2-1) at h
    linarith only [h]
  have slope:=actual_outer_sqrt_ernst_same_log_radial_price r w A (L x) (p x) (v x) (e x) (j x)
    (fun i=>x i/r) (normCutSpatialPartial L x) (normCutSpatialPartial p x)
    (normCutSpatialPartial v x) (normCutSpatialPartial e x) (normCutSpatialPartial j x)
    r0 w1 wr A1 lc (by linarith only [pLo,r0]) sq0 diff xn nx pv vv ev jv
    (fun i=>(axis i).1) (fun i=>(axis i).2.1) (fun i=>(axis i).2.2.1) (fun i=>(axis i).2.2.2)
  -- The very same square monopole gives a uniform Cartesian first price for Λ.
  have Lcap:L x≤B*r:=by
    have h: L x-r≤(4*A^2+A)*w:=(le_abs_self _).trans slope.2.1
    have z: (4*A^2+A)*w≤(4*A^2+A)*r:=mul_le_mul_of_nonneg_left wr (by positivity)
    have ha:A≤A^2:=by nlinarith only [mul_nonneg a0 (sub_nonneg.mpr A1)]
    have u: (4*A^2+A)*r≤(12*A^2+1)*r:=mul_le_mul_of_nonneg_right (by nlinarith only [ha,sq_nonneg A]) r0.le
    unfold B
    linarith only [h,z,u]
  have bcap:b x≤B:=by
    change L x/(2*m x)≤B
    apply (div_le_iff₀ (mul_pos (by norm_num) mp)).2
    exact Lcap.trans (mul_le_mul_of_nonneg_left (by linarith only [ml]) (by unfold B;positivity))
  have lprice(i:Ix3):|normCutSpatialPartial L x i|≤C:=by
    have h:=slope.2.2.1 i
    have k0:0≤((1+8*A^2)*A)+14*A^2:=by positivity
    have z:(((1+8*A^2)*A)+14*A^2)*w/r≤((1+8*A^2)*A)+14*A^2:=
      (div_le_iff₀ r0).2 (mul_le_mul_of_nonneg_left wr k0)
    calc
      _≤|normCutSpatialPartial L x i-x i/r|+|x i/r|:=by
        simpa only [sub_add_cancel] using abs_add_le (normCutSpatialPartial L x i-x i/r) (x i/r)
      _≤(((1+8*A^2)*A)+14*A^2)+1:=add_le_add (h.trans z) (xn i)
      _≤C:=by unfold C;linarith only [k0]
  refine ⟨lc,Lcap,ml,mh,Ld,bd,(radialPrice 0).2.1,bcap,fun i=>⟨lprice i,?_⟩⟩
  exact (radialPrice i).2.2

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- An actual ADM receipt supplies the two independent coefficients of the
genuine maximal-graph flux on its original harmonic coordinates: the
logarithmic derivative budget of f/((1-f)Λ), and the sharper mixed
stationary covector. No slope or model is used in this result. -/
theorem the_same_original_ADM_Ernst_and_physical_shift_supply_the_actual_graph_coefficients_in_every_raw_cartesian_direction
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ)
    (D:RestActualOriginalPhysicalEndReceipt H τ) (mp:0<D.sameADMMass) :
    let C:=D.A.toPhysicalChart
    let Z:=restTimeWrittenSlice τ
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let Er:=fun y=>C.ernst ψ (Z y)
    let f:=fun y=> -(C.metric (Z y) 0 0)
    let q:=fun y=>1+C.metric (Z y) 0 0
    let L:=fun y=>Real.sqrt (f y/Complex.normSq (actualWeakErnstU Er y))
    let σ:=fun y=>f y/(q y*L y)
    let θ:=fun y=>restActualPhysicalOrbitShift C.metric (Z y)
    ∃R≥1,∃B≥1,∀x:SpaceModel,R<‖x‖→
      0<q x ∧ 0<L x ∧ L x≤B*‖x‖ ∧ DifferentiableAt ℝ L x ∧
      (1/8:ℝ)≤σ x ∧ σ x≤B ∧ DifferentiableAt ℝ σ x ∧
      ∀i:Ix3, |normCutSpatialPartial L x i|≤B ∧
        |normCutSpatialPartial σ x i|≤B*(1+Real.log ‖x‖)^2/‖x‖^2 ∧
        DifferentiableAt ℝ (fun y=>θ y i) x ∧
        |θ x i|≤B*(1+Real.log ‖x‖)/‖x‖^2 ∧
        ∀j:Ix3,|normCutSpatialPartial (fun y=>θ y i) x j|≤B*(1+Real.log ‖x‖)/‖x‖^3:=by
  intro C Z ψ Er f q L σ θ
  let μ:=D.sameADMMass
  let Φ:=fun y=>C.complexPotential (Z y)
  let β₀:=(D.critical.coefficient (.inr false):ℂ)+Complex.I*(D.critical.coefficient (.inr true):ℂ)
  let E₁:=fun y=>Er (μ • y)
  let Φ₁:=fun y=>Φ (μ • y)
  let β:=β₀/(μ:ℂ)
  let U₁:=actualWeakErnstU E₁
  let L₁:=fun y=>Real.sqrt (actualOuterSamePhysicalLamSquare E₁ Φ₁ y)
  let m₁:=actualOuterSamePhysicalMassCeiling E₁ Φ₁
  let s₁:=fun y=>L₁ y/(2*m₁ y)
  obtain ⟨R₀,R01,K₀,K00,raw⟩:=
    rest_mass_the_single_original_H_and_its_true_unscaled_ADM_receipt_alone_produce_all_complex_Ernst_and_native_Maxwell_critical_first_rows_jointly_on_the_entire_physical_tail H τ D
  let K:=K₀*(1+|Real.log μ|)/μ^2
  have K0:0≤K:=by unfold K;positivity
  let A:=2+2*‖β‖+16*K+12*(1+‖β‖)*K
  have A2:2≤A:=by
    dsimp only [A]
    have q0:0≤12*(1+‖β‖)*K:=by positivity
    linarith only [K0,norm_nonneg β,q0]
  let P:=2+12*A^2
  let G:=1+2*((1+8*A^2)*A+14*A^2)
  let J:=10*(6*A^2)^2+2*(6*A^2)
  have P0:0≤P:=by unfold P;positivity
  have G0:0≤G:=by unfold G;positivity
  have J0:0≤J:=by unfold J;positivity
  let c:=1+|Real.log μ|
  have c0:0≤c:=by unfold c; positivity
  have tinyK:=rest_actual_log_over_radius_zero.const_mul K
  rw [mul_zero] at tinyK
  obtain ⟨TK,tK⟩:=eventually_atTop.mp
    (tinyK.eventually_le_const (by norm_num:(0:ℝ)<1/2))
  have tinyA:=rest_actual_log_over_radius_zero.const_mul A
  rw [mul_zero] at tinyA
  obtain ⟨TA,tA⟩:=eventually_atTop.mp
    (tinyA.eventually_le_const (by norm_num:(0:ℝ)<1/4))
  obtain ⟨F,F0,log2⟩:=actual_outer_log_power_bounded_by_any_small_power 2 (1/2:ℝ) (by norm_num)
  let T:=max (max 4 (R₀/μ)) (max (4*(A^2+1)) (max (F^2) (max TK TA)))
  have t4:4≤T:=(le_max_left _ _).trans (le_max_left _ _)
  have t0:0<T:=(by norm_num:(0:ℝ)<4).trans_le t4
  have unite (y:SpaceModel) (hy:T<‖y‖) :
      U₁ y≠0 ∧ ‖y‖/2≤L₁ y ∧ L₁ y≤P*‖y‖ ∧ ‖y‖/2≤m₁ y ∧ m₁ y≤2*‖y‖ ∧
      DifferentiableAt ℝ L₁ y ∧ DifferentiableAt ℝ s₁ y ∧
      (1/8:ℝ)≤s₁ y ∧ s₁ y≤P ∧ ∀i:Ix3,|normCutSpatialPartial L₁ y i|≤G ∧
        |normCutSpatialPartial s₁ y i|≤J*(1+Real.log ‖y‖)^2/‖y‖^2:=by
    let r:=‖y‖
    have r4:4≤r:=t4.trans hy.le
    have r1:1≤r:=(by norm_num:(1:ℝ)≤4).trans r4
    have r0:0<r:=zero_lt_one.trans_le r1
    have rawFar:R₀<‖μ • y‖:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos mp,mul_comm μ]
      exact (div_lt_iff₀ mp).mp (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hy)
    obtain ⟨ve,vp,jv⟩:=raw (μ • y) rawFar
    have samem:(2*μ)/μ=2:=by rw [mul_div_assoc,div_self mp.ne',mul_one]
    obtain ⟨ue,up,uv⟩:=rest_actual_complex_critical_rate_survives_same_dilation Er Φ
      (2*μ) μ β₀ K₀ mp K00 y r1 (R01.trans rawFar.le) ve vp jv
    rw [samem] at uv
    have kr:K*(1+Real.log r)/r≤1/2:=by
      have hk:TK≤T:= ((le_max_left TK TA).trans (le_max_right (F^2) _)).trans
        ((le_max_right (4*(A^2+1)) _).trans (le_max_right (max 4 (R₀/μ)) _))
      simpa only [←mul_div_assoc] using tK r (hk.trans hy.le)
    have ar:A*(1+Real.log r)≤r/4:=by
      have hl:TA≤T:= ((le_max_right TK TA).trans (le_max_right (F^2) _)).trans
        ((le_max_right (4*(A^2+1)) _).trans (le_max_right (max 4 (R₀/μ)) _))
      have H:A*(1+Real.log r)/r≤1/4:=by simpa only [←mul_div_assoc] using tA r (hl.trans hy.le)
      exact ((div_le_iff₀ r0).mp H).trans_eq (by ring)
    have sr:A^2+1≤r/4:=by
      have h:(4*(A^2+1))≤T:=(le_max_left _ _).trans (le_max_right _ _)
      linarith only [h,hy]
    have w2:(1+Real.log r)^2≤r:=by
      have low:F^2≤r:=((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hy.le
      have v:F≤Real.sqrt r:=Real.le_sqrt_of_sq_le low
      calc
        _≤F*r^(1/2:ℝ):=log2 r r1
        _=F*Real.sqrt r:=by rw [Real.sqrt_eq_rpow]
        _≤Real.sqrt r*Real.sqrt r:=mul_le_mul_of_nonneg_right v (Real.sqrt_nonneg r)
        _=r:=by rw [←pow_two,Real.sq_sqrt r0.le]
    have nz:U₁ y≠0:=(actual_outer_same_unit_critical_log_produces_P_C_rate E₁ Φ₁ β K y
      r1 K0 kr ue up uv).1
    have uRows:ActualOuterErnstFourRealPrices E₁ Φ₁ β A y:=
      actual_outer_same_unit_log_reciprocal_ratio_four_real_slots E₁ Φ₁ β K y r1 K0 kr ue up uv
    exact ⟨nz,actual_unit_reciprocal_pressure_owns_its_finite_first_rows E₁ Φ₁ β y A A2 r4 ar sr w2 ue up nz uRows⟩
  have read (y:SpaceModel) (hy:T<‖y‖) :
      0<q (μ • y) ∧ L₁ y=L (μ • y) ∧ s₁ y=σ (μ • y):=by
    have u:=unite y hy
    have mp₁:0<m₁ y:=(half_pos (t0.trans hy)).trans_le u.2.2.2.1
    have Lp₁:0<L₁ y:=(half_pos (t0.trans hy)).trans_le u.2.1
    let x:=μ • y
    let d:=Complex.normSq (actualWeakErnstU Er x)
    have dn:0<d:=Complex.normSq_pos.mpr u.1
    have fRead:=actualOuter_same_ernst_pressure_formulae_equal_metric_Killing_norm_and_lapse C ψ τ x u.1
    change actualOuterSamePhysicalLamSquare E₁ Φ₁ y=f x/d ∧ m₁ y=(1-f x)/(2*d) at fRead
    have lr:L₁ y=L x:=by change Real.sqrt (actualOuterSamePhysicalLamSquare E₁ Φ₁ y)=_;rw [fRead.1]
    have qR:q x=1-f x:=by unfold q f;ring
    have mm:m₁ y*(2*d)=q x:=(eq_div_iff (mul_ne_zero (by norm_num) dn.ne')).1 (qR.symm ▸ fRead.2)
    have qp:0<q x:=mm ▸ mul_pos mp₁ (mul_pos (by norm_num) dn)
    have lp:0<L x:=lr ▸ Lp₁
    have ff:0<f x/d:=Real.sqrt_pos.mp lp
    have sq:(L x)^2*d=f x:=(eq_div_iff dn.ne').1 (Real.sq_sqrt ff.le)
    refine ⟨qp,lr,?_⟩
    change L₁ y/(2*m₁ y)=f x/(q x*L x)
    rw [lr,←mm,←sq]
    field_simp [mp₁.ne',dn.ne',lp.ne'] <;> ring
  obtain ⟨RT,Aθ,T0,θLog⟩:=rest_actual_same_physical_orbit_theta_log_first_jet D.critical D.cutDomain
  obtain ⟨RD,Kθ,RD1,Kθ0,θSmooth⟩:=rest_mass_actual_same_harmonic_shift_has_true_first_jet_price D.critical D.cutDomain
  let R:=max (μ*T) (max RT (max RD 1))
  let B:=max (max (max 1 Aθ) (max P (P/μ))) (max (G/μ) (μ*J*c^2))
  have B1:1≤B:=((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  refine ⟨R,((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _),B,B1,?_⟩
  intro x X
  let r:=‖x‖
  let y:=μ⁻¹ • x
  have back (z:SpaceModel):μ • (μ⁻¹ • z)=z:=by rw [smul_smul,mul_inv_cancel₀ mp.ne',one_smul]
  have eqr:‖y‖=r/μ:=by
    unfold y r
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr mp),div_eq_mul_inv,mul_comm]
  have ry:T<‖y‖:=by
    rw [eqr]
    apply (lt_div_iff₀ mp).2
    exact (mul_comm T μ).symm ▸ (le_max_left _ _).trans_lt X
  have r1:1≤r:=((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans X.le)
  have rp:0<r:=zero_lt_one.trans_le r1
  have wr0:0<‖y‖:=t0.trans ry
  obtain ⟨Q0,Lv,sv⟩:=read y ry
  rw [show μ • y=x from back x] at Q0 Lv sv
  obtain ⟨_,Llo,Lhi,_,_,DL,Ds,slo,shi,jets⟩:=unite y ry
  have opens:∀ᶠz in 𝓝 x,T<‖μ⁻¹ • z‖:=
    ((continuous_const_smul (μ⁻¹ : ℝ)).norm.continuousAt) (lt_mem_nhds ry)
  have germL:(fun z=>L₁ (μ⁻¹ • z))=ᶠ[𝓝 x] L:=by
    filter_upwards [opens] with z hz
    simpa only [back] using (read (μ⁻¹ • z) hz).2.1
  have germs:(fun z=>s₁ (μ⁻¹ • z))=ᶠ[𝓝 x] σ:=by
    filter_upwards [opens] with z hz
    simpa only [back] using (read (μ⁻¹ • z) hz).2.2
  have HL:HasFDerivAt L (μ⁻¹ • fderiv ℝ L₁ y) x:=
    (actual_native_real_axis_under_dilation L₁ μ⁻¹ x DL).congr_of_eventuallyEq germL.symm
  have HS:HasFDerivAt σ (μ⁻¹ • fderiv ℝ s₁ y) x:=
    (actual_native_real_axis_under_dilation s₁ μ⁻¹ x Ds).congr_of_eventuallyEq germs.symm
  have dl (i:Ix3):normCutSpatialPartial L x i=μ⁻¹*normCutSpatialPartial L₁ y i:=by
    unfold normCutSpatialPartial
    rw [HL.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have ds (i:Ix3):normCutSpatialPartial σ x i=μ⁻¹*normCutSpatialPartial s₁ y i:=by
    unfold normCutSpatialPartial
    rw [HS.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have bL:P/μ≤B:=((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have bS:P≤B:=((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have bdL:G/μ≤B:=(le_max_left _ _).trans (le_max_right _ _)
  have bdS:μ*J*c^2≤B:=(le_max_right _ _).trans (le_max_right _ _)
  have bθ:Aθ≤B:=((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have rawLog:0≤1+Real.log r:=by linarith only [Real.log_nonneg r1]
  have unitLog:0≤1+Real.log ‖y‖:=by
    have a:1≤‖y‖:=(by norm_num:(1:ℝ)≤4).trans (t4.trans ry.le)
    linarith only [Real.log_nonneg a]
  have logs:1+Real.log ‖y‖≤c*(1+Real.log r):=by
    rw [eqr,Real.log_div rp.ne' mp.ne']
    unfold c
    nlinarith only [neg_le_abs (Real.log μ),mul_nonneg (abs_nonneg (Real.log μ)) (Real.log_nonneg r1)]
  have capL:L x≤B*r:=by
    rw [Lv,eqr] at Lhi
    exact Lhi.trans ((show P*(r/μ)=(P/μ)*r by ring).le.trans (mul_le_mul_of_nonneg_right bL rp.le))
  refine ⟨Q0,Lv ▸ (half_pos wr0).trans_le Llo,capL,HL.differentiableAt,
    sv ▸ slo,(sv ▸ shi).trans bS,HS.differentiableAt,?_⟩
  intro i
  have θFar : RT < ‖x‖ := ((le_max_left RT (max RD 1)).trans (le_max_right (μ*T) _)).trans_lt X
  obtain ⟨θval,θjet⟩:=θLog x θFar i
  have shiftFar : RD < ‖x‖ := (((le_max_left RD 1).trans (le_max_right RT _)).trans (le_max_right (μ*T) _)).trans_lt X
  have θd: DifferentiableAt ℝ (fun y=>θ y i) x:=(θSmooth x shiftFar i).1
  refine ⟨?_,?_,θd,?_,?_⟩
  · rw [dl,abs_mul,abs_of_pos (inv_pos.mpr mp)]
    exact ((mul_le_mul_of_nonneg_left (jets i).1 (inv_pos.mpr mp).le).trans_eq (by ring)).trans bdL
  · rw [ds,abs_mul,abs_of_pos (inv_pos.mpr mp)]
    calc
      _≤μ⁻¹*(J*(1+Real.log ‖y‖)^2/‖y‖^2):=
        mul_le_mul_of_nonneg_left (jets i).2 (inv_pos.mpr mp).le
      _≤μ⁻¹*(J*(c*(1+Real.log r))^2/‖y‖^2):=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ unitLog logs 2) J0) (sq_nonneg _))
          (inv_pos.mpr mp).le
      _=(μ*J*c^2)*(1+Real.log r)^2/r^2:=by rw [eqr];field_simp [mp.ne',rp.ne'] <;> ring
      _≤_:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right bdS (sq_nonneg _)) (sq_nonneg _)
  · exact θval.trans ((mul_le_mul_of_nonneg_right bθ (div_nonneg rawLog (sq_nonneg r))).trans_eq (by ring))
  · intro j
    exact (θjet j).trans ((mul_le_mul_of_nonneg_right bθ (div_nonneg rawLog (pow_nonneg rp.le 3))).trans_eq (by ring))

#print axioms the_same_original_ADM_Ernst_and_physical_shift_supply_the_actual_graph_coefficients_in_every_raw_cartesian_direction
end
end EMClassification.Tod3.C30RSeatFlux
