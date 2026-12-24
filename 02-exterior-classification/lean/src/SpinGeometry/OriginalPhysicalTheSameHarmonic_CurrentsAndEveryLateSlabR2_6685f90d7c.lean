import C30RSeatSpin.MarkedEndTrueSlabVolume
import _native_ldh_flux_15.C30RSeatFluxSameOriginalADMSuppliesTrueGraphCoefficientJets
import _native_ldh_flux_15.C30RSeatFluxNativeSpinObserverSamePhysicalJetInEitherHodgeHand
import integration_tod3.SpinActualOuterSameFrameFirstPrice
import integration_tod3.SpinActualTheOriginalSpinCoframeReadsTheTrueUnscaledCylindricalHeightUsingOnlyTheInverseMetric
import integration_tod3.SpinActualTheTrueWrittenMaxwellVectorErrorAgainstTheOriginalHeightGradientPaysTheEntireUnscaledRimAndItsDerivativeBound

/-! The physical ADM end needs bounds on the two currents separately,
not just their switched combination. The same two unscaled vector
remainders, the actual first optical derivative, the exact unshifted
ADM radius, and the original metric volume supply those bounds. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Metric Matrix Topology MeasureTheory Tod4 SpinClifford
open RestHarmonic SpinEnd PairedGeometry SwitchedFlux
open EMClassification.Tod3.SpinEnd.C30RSeatSpin
open scoped Topology ContDiff Matrix Manifold BigOperators ENNReal
noncomputable section
set_option autoImplicit false

private theorem late_adm_log_reading_is_the_same_true_covariant_jet
    {Q : Type*} [TopologicalSpace Q] {A : ActualSpatialMetricAtlas Q}
    (F : ActualC30RMarkedSpinLift A) (E Z : RestActualSpatialDivergenceField A)
    (O : Set Q) (oo : IsOpen O) (p q : Q) (qo : q∈O) (op : O⊆(A.chart p).source)
    (d : Q→ℝ) (rad : ∀x∈O,d x=Real.log ‖A.chart p x‖)
    (nz : A.chart p q≠0)
    (sy : ∀i j,A.metric p (A.chart p q) i j=A.metric p (A.chart p q) j i)
    (ps : ∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p (A.chart p q)) v) :
    let y := A.chart p q
    let h := A.metric p
    let w := actualNativeFrameD h (fun x=>Real.log ‖x‖) y
    let v := F.nativeScalarGradient q (d ∘ (A.chart q).symm) (A.chart q q)
    SpinClifford.dot v v=sq3 w ∧
      E.pairing d q=dot3 w ((actualSpinCoframe (h y)).mulVec (E.vector p y).ofLp) ∧
      Z.pairing d q=dot3 w ((actualSpinCoframe (h y)).mulVec (Z.vector p y).ofLp) := by
  intro y h w v
  let e := A.chart q
  let x := e q
  let T := A.transition q p
  let ℓ : SpaceModel→ℝ := fun z=>Real.log ‖z‖
  have xS := A.memSource q
  have pS : q∈(A.chart p).source := op qo
  have hx : x∈e.target := e.map_source xS
  have hy : y∈(A.chart p).target := (A.chart p).map_source pS
  have Tx : T x=y := A.transition_reads (p:=q) (q:=p) (x:=q) xS
  have Ti : DifferentiableAt ℝ T x := A.transitionDiff q p q ⟨xS,pS⟩
  have g : Tendsto e.symm (𝓝 x) (𝓝 q) := by
    simpa only [x,e.left_inv xS] using (e.continuousAt_symm hx).tendsto
  have germ : (d ∘ e.symm)=ᶠ[𝓝 x] ℓ ∘ T :=
    (g.eventually (oo.mem_nhds qo)).mono (fun z hz=>rad _ hz)
  have ℓd : DifferentiableAt ℝ ℓ y := by
    let c : SpaceModel→ℝ := fun u=>(1:ℝ)/2*Real.log (‖u‖^2)
    have C : c=ℓ := by
      funext u
      simp only [c,ℓ,Real.log_pow]
      push_cast
      ring
    have J := ((Real.hasDerivAt_log (pow_ne_zero 2 ((norm_pos_iff.mpr nz).ne'))).comp_hasFDerivAt
      y (hasFDerivAt_id y).norm_sq).const_mul ((1:ℝ)/2)
    rw [←C]
    exact J.differentiableAt
  have dT : DifferentiableAt ℝ ℓ (T x) := Tx.symm ▸ ℓd
  have df := (dT.hasFDerivAt.comp x Ti.hasFDerivAt).fderiv
  rw [←germ.fderiv_eq (𝕜:=ℝ)] at df
  have pair (V : RestActualSpatialDivergenceField A) :
      V.pairing d q=dot3 w ((actualSpinCoframe (h y)).mulVec (V.vector p y).ofLp) := by
    have moved := V.changes q p q ⟨xS,pS⟩
    change fderiv ℝ T x (V.vector q x)=V.vector p y at moved
    unfold RestActualSpatialDivergenceField.pairing
    change fderiv ℝ (d∘e.symm) x (V.vector q x)=_
    rw [df,ContinuousLinearMap.comp_apply,moved,Tx]
    exact (actual_spin_native_directional_derivative_transfers h ℓ y (V.vector p y) sy ps).symm
  refine ⟨?_,pair E,pair Z⟩
  let J := actualSpatialTransferMatrix (fderiv ℝ T x)
  let a := normCutSpatialPartial ℓ y
  let b := normCutSpatialPartial (d ∘ e.symm) x
  have pull : A.metric q x=J.transpose*h y*J := by
    have H := A.metricTransition q p q ⟨xS,pS⟩
    change A.metric q x=J.transpose*h (T x)*J at H
    rwa [Tx] at H
  have hu : IsUnit (h y).det := isUnit_iff_ne_zero.mpr (A.metricPositive p y hy).ne'
  have ju : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro zz
    have H := congrArg Matrix.det pull
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,zz,zero_mul,zero_mul] at H
    exact (A.metricPositive q x hx).ne' H
  have cov : b=J.transpose.mulVec a := by
    funext i
    unfold b normCutSpatialPartial
    rw [df]
    change fderiv ℝ ℓ (T x) (fderiv ℝ T x (endUnitAxis i))=∑j : Ix3,J j i*a j
    rw [Tx,←sum_smul_endUnitAxis (fderiv ℝ T x (endUnitAxis i)),map_sum]
    simp only [map_smul,smul_eq_mul,J,actual_spatial_transfer_axis]
    rfl
  have qd := actual_spin_any_native_registered_coframe_gives_the_inverse_physical_metric_price_of_a_scalar_jet
    F q (d ∘ e.symm) x hx
  change SpinClifford.dot v v=spinPhysicalQuadratic (A.metric q x)⁻¹ b at qd
  have wd := actual_spin_outer_frame_dual_norm_same_inverse (h y) a sy ps
  change sq3 w=spinPhysicalQuadratic (h y)⁻¹ a at wd
  rw [qd,wd,actual_spin_physical_quadratic_reads_dot_mulVec,actual_spin_physical_quadratic_reads_dot_mulVec]
  calc
    _=dot3 (J.transpose.mulVec a) ((A.metric q x)⁻¹.mulVec b) := by rw [←cov]
    _=dot3 a (J.mulVec ((A.metric q x)⁻¹.mulVec b)) := actual_spin_transpose_pairing_mulVec J a _
    _=_ := by rw [cov,rest_mass_spatial_raising_same_Gram_recharts _ _ J hu ju pull]

variable {M S Q : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Q]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Q]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q] [Nonempty Q]
  [T2Space Q] [LocallyCompactSpace Q]

set_option maxHeartbeats 14000000 in
theorem the_original_ADM_optical_height_and_its_two_signed_vector_limits_pay_both_separate_physical_log_derivatives_and_the_actual_late_volume
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (mp : 0<D.sameADMMass)
    (A : ActualSpatialMetricAtlas Q) (F : ActualC30RMarkedSpinLift A)
    (E Z : RestActualSpatialDivergenceField A) (p : Q) (O : Set Q) (oo : IsOpen O)
    (os : O⊆(A.chart p).source) (d : Q→ℝ)
    (radius : ∀q∈O,d q=Real.log ‖A.chart p q‖)
    (R₀ : ℝ) (target : ∀y : SpaceModel,R₀≤‖y‖→y∈(A.chart p).target)
    (sy : ∀y∈(A.chart p).target,∀i j,A.metric p y i j=A.metric p y j i)
    (ps : ∀y∈(A.chart p).target,∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (W : SpaceModel≃L[ℝ]SpaceModel) (ε : Ix3→ℝ)
    (sgn : ∀i,ε i=1 ∨ ε i= -1) (coords : ∀y i,W y i=ε i*y i) :
    let f := Filter.comap (fun y : SpaceModel=>‖y‖) atTop
    let L := trueOuterErnstLapse H τ D ∘ W
    let h := A.metric p
    Tendsto (fun y i j=>nativeSpinConformalMetric h L y i j) f (𝓝 actualSpinIdentitySlots) →
    Tendsto (fun y=>L y/‖y‖) f (𝓝 D.sameADMMass⁻¹) →
    (∀s : ℝ,|s|≤1→Tendsto (fun y=>L y • (actualSpinCoframe (h y) *ᵥ
      (E.vector p y-(s/2) • Z.vector p y).ofLp)-actualNativeFrameD h L y) f (𝓝 0)) →
    ∃ (T V B C : ℝ),0≤V ∧
      (∀s≥T,A.volume {q|q∈O ∧ d q∈Icc s (s+1)}≤ENNReal.ofReal V) ∧
      ∀q∈O,T≤d q→
        let w := F.nativeScalarGradient q (d ∘ (A.chart q).symm) (A.chart q q)
        SpinClifford.dot w w≤B ∧ |E.pairing d q|≤C ∧ |Z.pairing d q|≤4*C := by
  classical
  intro f L h near cal err
  let μ := D.sameADMMass
  have μp : 0<μ := mp
  let r : SpaceModel→ℝ := fun y=>‖y‖
  let ℓ : SpaceModel→ℝ := fun y=>Real.log ‖y‖
  let G := fun y=>actualNativeFrameD h ℓ y
  let H₁ := fun y=>actualNativeFrameD h L y
  let EV := fun y=>actualSpinCoframe (h y) *ᵥ (E.vector p y).ofLp
  let ZV := fun y=>actualSpinCoframe (h y) *ᵥ (Z.vector p y).ofLp
  let v := fun (s : ℝ) y=>L y • (EV y-(s/2) • ZV y)-H₁ y
  obtain ⟨wiso,_,waxis,_⟩:=
    actual_ADM_observer_diagonal_sign_is_a_radius_preserving_involution_with_the_same_real_axis_columns W ε sgn coords
  have far : Tendsto r f atTop := tendsto_comap
  have dom : ∀ᶠ y in f,y∈(A.chart p).target := (far.eventually_ge_atTop R₀).mono (fun y hh => target y hh)
  obtain ⟨R,R1,B,B1,body⟩ :=
    the_same_original_ADM_Ernst_and_physical_shift_supply_the_actual_graph_coefficients_in_every_raw_cartesian_direction H τ D mp
  have dl : ∀ᶠ y in f,0<L y ∧ ∀i,|normCutSpatialPartial L y i|≤B := by
    filter_upwards [far.eventually_gt_atTop R] with y hy
    have bW : R<‖W y‖ := by rw [wiso];exact hy
    obtain ⟨_,lp,_,ld,_,_,_,jj⟩:=body (W y) bW
    refine ⟨lp,fun i=>?_⟩
    have raw : DifferentiableAt ℝ (trueOuterErnstLapse H τ D) (W y) := ld
    have c := (raw.hasFDerivAt.comp y W.toContinuousLinearMap.hasFDerivAt).fderiv
    change fderiv ℝ L y=(fderiv ℝ (trueOuterErnstLapse H τ D) (W y)).comp W.toContinuousLinearMap at c
    unfold normCutSpatialPartial
    rw [c,ContinuousLinearMap.comp_apply]
    change |(fderiv ℝ (trueOuterErnstLapse H τ D) (W y)) (W (endUnitAxis i))|≤B
    rw [waxis i,map_smul,smul_eq_mul,abs_mul]
    have price : |(fderiv ℝ (trueOuterErnstLapse H τ D) (W y)) (endUnitAxis i)|≤B := (jj i).1
    rcases sgn i with e|e
    · simpa only [e,abs_one,one_mul] using price
    · simpa only [e,abs_neg,abs_one,one_mul] using price
  have gm : ∀ᶠ y in f,0<L y ∧ IsUnit (h y).det ∧ (∀i j,h y i j=h y j i) ∧
      ∀u : V3,u≠0→0<spinPhysicalQuadratic (h y) u := by
    filter_upwards [dl,dom] with y dy yt
    exact ⟨dy.1,isUnit_iff_ne_zero.mpr (A.metricPositive p y yt).ne',sy y yt,ps y yt⟩
  have near' : Tendsto (fun y=>L y^2 • h y) f (𝓝 (1:SpinRealMatrix)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp near) i)) j
  have ll : Tendsto (fun y=>L y/L y) f (𝓝 (1:ℝ)) :=
    tendsto_const_nhds.congr' (dl.mono (fun _ q=> (div_self q.1.ne').symm))
  let J := μ⁻¹+1
  have J1 : 1≤J := by have t := inv_nonneg.mpr mp.le;dsimp only [J];linarith
  have Js : 0≤J := zero_le_one.trans J1
  have logprice : ∀ᶠy in f,∀i,|(L y • normCutSpatialPartial ℓ y) i|≤J := by
    have calA := cal.abs
    rw [abs_of_pos (inv_pos.mpr mp)] at calA
    filter_upwards [far.eventually_gt_atTop (0:ℝ),calA.eventually_le_const (lt_add_one _)] with y ry k
    have yp : 0<‖y‖ := ry
    intro i
    change |L y*normCutSpatialPartial ℓ y i|≤J
    rw [actual_spin_distinguished_true_log_radius_has_native_cartesian_derivative _ (norm_pos_iff.mp yp)]
    rw [show L y*((‖y‖^2)⁻¹*y i)=(L y/‖y‖)*(y i/‖y‖) by field_simp [yp.ne'],abs_mul,
      abs_div (y i) ‖y‖,abs_of_pos yp]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one yp).mpr
      (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i))).trans k
  have Gsq : ∀ᶠ y in f,sq3 (G y)≤(9*J)^2 := by
    have b := actual_spin_outer_native_covector_bounded_by_cartesian_rows h L L
      (fun y=>L y • normCutSpatialPartial ℓ y) J Js gm near' ll logprice
    filter_upwards [dl,b] with y yl z
    rw [Matrix.mulVec_smul,smul_smul,inv_mul_cancel₀ yl.1.ne',one_smul] at z
    exact z.trans (by nlinarith only [sq_nonneg J])
  have Hsq : ∀ᶠ y in f,sq3 ((L y)⁻¹ • H₁ y)≤(9*B)^2 := by
    have b := actual_spin_outer_native_covector_bounded_by_cartesian_rows h L L
      (normCutSpatialPartial L) B (zero_le_one.trans B1) gm near' ll (dl.mono (fun _ t=>t.2))
    exact b.mono (fun _ t=>t.trans (by nlinarith only [sq_nonneg B]))
  have evLim (s : ℝ) (hs : |s|≤1) : Tendsto (v s) f (𝓝 0) := by
    have eq (y : SpaceModel) :
      actualSpinCoframe (h y) *ᵥ (E.vector p y-(s/2) • Z.vector p y).ofLp=EV y-(s/2) • ZV y := by
      change actualSpinCoframe (h y) *ᵥ ((E.vector p y).ofLp-(s/2) • (Z.vector p y).ofLp)=_
      rw [Matrix.mulVec_sub,Matrix.mulVec_smul]
    simpa only [v,eq] using err s hs
  let K := 9*J*(9*B)+1
  have K0 : 0≤K := by dsimp only [K];positivity
  have dotBound (s : ℝ) (hs : |s|≤1) : ∀ᶠ y in f,
      |dot3 (G y) (EV y)-(s/2)*dot3 (G y) (ZV y)|≤K := by
    have dec := actual_spin_any_bounded_true_normal_covector_contracts_a_vanishing_unscaled_native_vector_to_zero
      G (v s) (9*J) (by positivity) Gsq (evLim s hs)
    have q := dec.abs.eventually_le_const (by norm_num : |(0:ℝ)|<1)
    have large : ∀ᶠy in f,1≤L y := by
      have z := cal.eventually_const_le (show μ⁻¹/2<μ⁻¹ by have a := inv_pos.mpr mp;dsimp only [μ] at a ⊢; linarith)
      filter_upwards [far.eventually_ge_atTop (2*μ),z] with y yy zy
      have n : 0<‖y‖ := (by dsimp only [μ];positivity : 0<2*μ).trans_le yy
      have l : (μ⁻¹/2)*‖y‖≤L y := (le_div_iff₀ n).mp zy
      have h0 : 1≤(μ⁻¹/2)*‖y‖ := by
        calc
          _ = (μ⁻¹/2)*(2*μ) := by field_simp [(show μ≠0 from mp.ne')]
          _ ≤ _ := mul_le_mul_of_nonneg_left yy (by positivity)
      exact h0.trans l
    filter_upwards [q,Gsq,Hsq,large] with y rem gB hB yL
    have y0 : 0<L y := zero_lt_one.trans_le yL
    let a := dot3 (G y) ((L y)⁻¹ • H₁ y)
    have c : |a|≤9*J*(9*B) := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs]
      calc
        _≤sq3 (G y)*sq3 ((L y)⁻¹ • H₁ y) := dotEuclidean_cauchy _ _
        _≤(9*J)^2*(9*B)^2 := mul_le_mul gB hB (norm_sq3_nonneg _) (sq_nonneg _)
        _=_ := by ring
    have rem1 : |dot3 (G y) (v s y)/L y|≤1 := by
      rw [abs_div,abs_of_pos y0,div_le_one₀ y0]
      exact rem.trans yL
    have eq : dot3 (G y) (EV y)-(s/2)*dot3 (G y) (ZV y)
        =a+dot3 (G y) (v s y)/L y := by
      simp only [a,v,dot3,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      field_simp [y0.ne'] <;> ring
    rw [eq]
    exact (abs_add_le _ _).trans (add_le_add c rem1)
  have individual : ∀ᶠ y in f,
      |dot3 (G y) (EV y)|≤K ∧ |dot3 (G y) (ZV y)|≤4*K := by
    filter_upwards [dotBound 0 (by norm_num),dotBound 1 (by norm_num)] with y t₀ t₁
    have et : |dot3 (G y) (EV y)|≤K := by simpa only [zero_div,zero_mul,sub_zero] using t₀
    have zt : |dot3 (G y) (ZV y)|≤4*K := by
      let a := dot3 (G y) (EV y)
      let b := dot3 (G y) (ZV y)
      have z := abs_sub a (a-(1:ℝ)/2*b)
      rw [show a-(a-(1:ℝ)/2*b)=b/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at z
      linarith only [z,et,t₁]
    exact ⟨et,zt⟩
  have den := measured_lapse_and_conformal_limit_give_the_true_cubic_volume_density
    id h L μ mp cal near
  have denB : ∀ᶠ y in f,‖y‖^3*actualHorizontalChartDensity h y≤μ^3+1 :=
    den.eventually_le_const (lt_add_one _)
  have both : ∀ᶠ y in f,y∈(A.chart p).target ∧
      ‖y‖^3*actualHorizontalChartDensity h y≤μ^3+1 ∧
      sq3 (G y)≤(9*J)^2 ∧ |dot3 (G y) (EV y)|≤K ∧ |dot3 (G y) (ZV y)|≤4*K := by
    filter_upwards [dom,denB,Gsq,individual] with y t b g i
    exact ⟨t,b,g,i⟩
  obtain ⟨B₀,Bfar,covers⟩ := Filter.mem_comap.mp both
  obtain ⟨r₀,selected⟩ := eventually_atTop.mp Bfar
  let T := max 2 r₀
  have bT : 1<T := (by norm_num : (1:ℝ)<2).trans_le (le_max_left _ _)
  have late (y : SpaceModel) (a : T≤‖y‖) :
      y∈(A.chart p).target ∧ ‖y‖^3*actualHorizontalChartDensity h y≤μ^3+1 ∧
        sq3 (G y)≤(9*J)^2 ∧ |dot3 (G y) (EV y)|≤K ∧ |dot3 (G y) (ZV y)|≤4*K := by
    apply covers
    change r y∈B₀
    exact selected (r y) ((le_max_right _ _).trans a)
  obtain ⟨V,V0,m⟩ := actual_same_outer_log_annulus_metric_volume_uniform A p
    T (μ^3+1) (by dsimp only [μ]; positivity) (fun y t=>(late y t).1) (fun y t=>(late y t).2.1)
  have radial (q : Q) (qo : q∈O) (qT : Real.log T≤d q) :
      0<‖A.chart p q‖ ∧ T≤‖A.chart p q‖ := by
    let y := A.chart p q
    have qlog : Real.log T≤Real.log ‖y‖ := (radius q qo) ▸ qT
    have y0 : 0<‖y‖ := by
      by_contra! h0
      have hn := le_antisymm h0 (norm_nonneg y)
      rw [hn,Real.log_zero] at qlog
      exact (not_le_of_gt (Real.log_pos bT)) qlog
    exact ⟨y0,(Real.log_le_log_iff (zero_lt_one.trans bT) y0).mp qlog⟩
  refine ⟨Real.log T,V,(9*J)^2,K,V0,?_,?_⟩
  · intro s st
    have rg : T≤Real.exp s := by
      simpa only [Real.exp_log (zero_lt_one.trans bT)] using Real.exp_le_exp.mpr st
    apply (measure_mono ?_).trans (m s rg)
    intro q hq
    refine ⟨A.chart p q,?_,(A.chart p).left_inv (os hq.1)⟩
    have yp := (radial q hq.1 (st.trans hq.2.1)).1
    obtain ⟨u,v⟩:=hq.2
    rw [radius q hq.1] at u v
    exact ⟨by simpa only [Real.exp_log yp] using Real.exp_le_exp.mpr u,
      by simpa only [Real.exp_log yp] using Real.exp_le_exp.mpr v⟩
  · intro q qo qt
    have a := late (A.chart p q) (radial q qo qt).2
    change _ ∧ _ ∧ _
    obtain ⟨j,e,z⟩:=late_adm_log_reading_is_the_same_true_covariant_jet F E Z O oo p q qo os d radius
      (norm_pos_iff.mp (radial q qo qt).1) (sy _ a.1) (ps _ a.1)
    refine ⟨j.trans_le a.2.2.1,?_,?_⟩
    · rw [e];exact a.2.2.2.1
    · rw [z];exact a.2.2.2.2

#print axioms the_original_ADM_optical_height_and_its_two_signed_vector_limits_pay_both_separate_physical_log_derivatives_and_the_actual_late_volume
end
end EMClassification.Tod3.C30RSeatFlux
