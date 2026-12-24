import C30RTod5TheSameOpticalContactOnTheOriginalUnscaledHarmonicTailPaysItsOneTrueHeightConstantAndFirstJetR3
import C30RSeatSpin.OriginalPhysicalTheOneUnscaledHarmonicADMReceiptPaysTheCompleteWeightedOpticalBackgroundSlopeAndShiftR2
import integration_tod3.SpinActualOneBareOriginalInputControlsTheFourRealReciprocalErnstAndMaxwellRatiosAndTheirEntireFirstJetsInEveryDirectionAtItsTrueMassAndPhase
import TOD4_TOD5_GRAPH_ACTUAL_ORIGINAL_UNIT_ERNST_PRESSURE_GEOMETRY_AND_SHIFT_R2
import integration_tod3.SpinActualTheGenuineOriginalUnscaledSpacetimeFixesThePositiveErnstLapseAtItsReciprocalADMMassOnTheWholeNativeOuterEnd

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.RestHarmonic Tod3.RestNewton Tod3.SwitchedFlux Tod3.StationaryRicci Tod3.SpinEnd
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000

private theorem c30rTod5_logBudgetSqrt (r : ℝ) (r1 : 1≤r) :
    1+Real.log r≤2*Real.sqrt r:=by
  have rp:=zero_lt_one.trans_le r1
  have s:=Real.sqrt_pos.2 rp
  have e : Real.log r=Real.log (Real.sqrt r)+Real.log (Real.sqrt r):=by
    rw [←Real.log_mul s.ne' s.ne',←sq,Real.sq_sqrt rp.le]
  linarith only [e,Real.log_le_sub_one_of_pos s]

private theorem c30rTod5_same_native_frequency_zero_rows
    (G : SpaceModel→Matrix Ix3 Ix3 ℝ) (θ : SpaceModel→Ix3→ℝ)
    (ga : ∀i : Ix3,actualOuterAllCartesianWeightedRates (fun x=>G x i i) 2 actualOuterPureWeight)
    (th : ∀i : Ix3,actualOuterAllCartesianWeightedRates (fun x=>θ x i) 2 actualOuterLogWeight):
    ∃R≥1,∃K≥0,∃T≥0,∀x : SpaceModel,R<‖x‖→
      (∀ i,G x i i≤K/‖x‖^2) ∧
      (∀ i,|θ x i|≤T*‖x‖^(-(3/2):ℝ)):=by
  classical
  have g i:=ga i []
  have t i:=th i []
  choose r r1 k k0 hr using g
  choose s s1 n n0 hs using t
  let R := 1+(∑i,r i)+(∑i,s i)
  let B := ∑i,k i
  let C := ∑i,n i
  have r0 (i:Ix3) : 0≤r i:=zero_le_one.trans (r1 i)
  have s0 (i:Ix3) : 0≤s i:=zero_le_one.trans (s1 i)
  have kr : 0≤∑i,r i:=Finset.sum_nonneg fun i _=>r0 i
  have ks : 0≤∑i,s i:=Finset.sum_nonneg fun i _=>s0 i
  have B0 : 0≤B:=Finset.sum_nonneg fun i _=>k0 i
  have C0 : 0≤C:=Finset.sum_nonneg fun i _=>n0 i
  have R1 : 1≤R:=by dsimp only [R];linarith only [kr,ks]
  refine ⟨R,R1,B,B0,2*C,by positivity,fun x X=>⟨?_,?_⟩⟩
  · intro i
    have l : r i≤∑j,r j:=Finset.single_le_sum (fun j _=>r0 j) (Finset.mem_univ i)
    have ri : r i≤R:=by dsimp only [R];linarith only [l,ks]
    have hb : k i≤B:=Finset.single_le_sum (fun j _=>k0 j) (Finset.mem_univ i)
    have a : |G x i i|≤k i/‖x‖^2:=by
      simpa only [restTrueCartesianIterated,List.length_nil,zero_add,actualOuterPureWeight,mul_one] using hr i x (ri.trans_lt X)
    exact (le_abs_self _).trans (a.trans (div_le_div_of_nonneg_right hb (sq_nonneg _)))
  · intro i
    have l : s i≤∑j,s j:=Finset.single_le_sum (fun j _=>s0 j) (Finset.mem_univ i)
    have si : s i≤R:=by dsimp only [R];linarith only [l,kr]
    have ht : n i≤C:=Finset.single_le_sum (fun j _=>n0 j) (Finset.mem_univ i)
    have x1:=R1.trans X.le
    have x0:=zero_lt_one.trans_le x1
    have a : |θ x i|≤n i*(1+Real.log ‖x‖)/‖x‖^2:=by
      simpa only [restTrueCartesianIterated,List.length_nil,zero_add,actualOuterLogWeight,mul_div_assoc] using hs i x (si.trans_lt X)
    have bp:0≤1+Real.log ‖x‖:=by linarith only [Real.log_nonneg x1]
    have e : ‖x‖^(-(3/2):ℝ)=Real.sqrt ‖x‖/‖x‖^2:=by
      rw [show -(3/2:ℝ)=(1/2:ℝ)-2 by norm_num,Real.rpow_sub x0,←Real.sqrt_eq_rpow,Real.rpow_two]
    calc
      _≤n i*(1+Real.log ‖x‖)/‖x‖^2:=a
      _≤C*(1+Real.log ‖x‖)/‖x‖^2:=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht bp) (sq_nonneg _)
      _≤C*(2*Real.sqrt ‖x‖)/‖x‖^2:=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (c30rTod5_logBudgetSqrt _ x1) C0) (sq_nonneg _)
      _=2*C*‖x‖^(-(3/2):ℝ):=by rw [e];ring

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- None of the fields on this tail depends on a choice of limiting
graph, another harmonic chart, or a normalization of the input mass.
The pressure and optical background are read at the very same genuine
harmonic ADM section; the temporary argument \(x/M\) is used only to
transport the estimates for the reciprocal and ratio potentials. -/
theorem c30rTod5_the_original_unscaled_harmonic_ernst_tail_already_supplies_its_every_optical_contact_background_slot
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ)
    (D : RestActualOriginalPhysicalEndReceipt H τ) (mp : 0<D.sameADMMass):
    let C:=D.A.toPhysicalChart
    let Z:=restTimeWrittenSlice τ
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let E:=fun x=>C.ernst ψ (Z x)
    let Φ:=fun x=>C.complexPotential (Z x)
    let U:=actualWeakErnstU E
    let f:=fun x=> -C.metric (Z x) 0 0
    let Λ:=fun x=>Real.sqrt (f x/Complex.normSq (U x))
    let p:=fun x=>(actualWeakErnstP E x).re
    let b:=fun x=> -(actualWeakErnstP E x).im
    let u:=fun x=>(actualWeakErnstC E Φ x).re^2+(actualWeakErnstC E Φ x).im^2
    let m:=actualOuterSamePhysicalMassCeiling E Φ
    let a:=fun x=>f x/((1-f x)*Λ x)
    let G:=fun x i j=>restActualPhysicalOrbitMetric C.metric (Z x) i j/(Λ x)^2
    let θ:=fun x=>restActualPhysicalOrbitShift C.metric (Z x)
    ∃R≥1, D.productRadius≤R ∧ D.cutRadius≤R ∧
      ∃κ>0,∃A≥0,∃B≥0,∃K≥0,∃T≥0,
        ∀x:SpaceModel,R<‖x‖→
          (Z x∈D.V ∧ 0<f x ∧ 0<1-f x ∧ U x≠0) ∧
          (1≤Λ x ∧ ‖x‖/κ≤Λ x ∧ 0≤p x ∧ 0≤u x ∧ u x≤A ∧ (b x)^2≤B*Λ x ∧
            (Λ x)^2=(p x)^2+(b x)^2+u x-1 ∧ m x=p x+1-u x/2) ∧
          (m x=(1-f x)/(2*Complex.normSq (U x)) ∧
            a x=Λ x*(Complex.normSq (U x)/(1-f x)) ∧ (1/8:ℝ)≤a x) ∧
          (∀i,G x i i≤K/‖x‖^2) ∧ (∀i,|θ x i|≤T*‖x‖^(-(3/2):ℝ)):=by
  intro C Z ψ E Φ U f Λ p b u m a G θ
  let μ:=D.sameADMMass
  let κ:=2*μ
  have kp:0<κ:=mul_pos (by norm_num) mp
  have kinv:1/κ<μ⁻¹:=by
    rw [one_div]
    exact (inv_lt_inv₀ kp mp).2 (by dsimp only [κ];linarith only [mp])
  let s:=max D.cutRadius 0+1
  have s0:0<s:=by dsimp only [s];linarith only [le_max_right D.cutRadius 0]
  have sc:D.cutRadius<s:=by dsimp only [s];linarith only [le_max_left D.cutRadius 0]
  let F:=Filter.comap (fun x:SpaceModel=>‖x‖) atTop
  have far:Tendsto (fun x:SpaceModel=>‖x‖) F atTop:=tendsto_comap
  have lim:Tendsto (fun x=>Λ x/‖x‖) F (𝓝 μ⁻¹):=
    (EMClassification.Tod3.SpinEnd.actual_spin_the_original_input_itself_provides_the_reciprocal_ADM_mass_lapse_uniformly_on_its_whole_physical_Cartesian_end_without_rescaling_the_spacetime
      H τ D mp s sc s0 (id:SpaceModel→SpaceModel) far).1
  have ev:∀ᶠx in F,1/κ≤Λ x/‖x‖:=lim.eventually_const_le kinv
  obtain ⟨Rlam,rlam⟩:=eventually_atTop.mp (eventually_comap.mp ev)
  obtain ⟨Rp,Rp1,J,J1,pcs⟩:=
    actual_spin_the_original_positive_mass_and_any_unit_duality_phase_supply_the_four_true_reciprocal_and_ratio_Log_prices_on_every_native_cartesian_ray_jointly
      H τ D mp 1 (by simp)
  have J0:0≤J:=zero_le_one.trans J1
  have jlim:=rest_actual_log_over_radius_zero.const_mul J
  rw [mul_zero] at jlim
  obtain ⟨Rl,jlog⟩:=eventually_atTop.mp (jlim.eventually_le_const (by norm_num:(0:ℝ)<1/2))
  obtain ⟨R₀,hR₀,prod,cut,pos,g,smoothA,smoothTh⟩:=
    Tod3.C30RSeatFlux.the_same_unscaled_ordinary_ADM_receipt_supplies_all_weighted_native_words_of_its_original_optical_background_slope_and_orbit_shift H τ D mp
  obtain ⟨R₁,hR₁,K,K0,T,T0,geom⟩:=c30rTod5_same_native_frequency_zero_rows G θ
    (fun i=>(g i i).2) (actualOuter_same_original_harmonic_orbit_shift_has_all_order_two_log_words D.critical D.cutDomain)
  let A:=2*J^2
  let B:=8*J^2
  let C₀:=B+2+3*A/2
  have A0:0≤A:=by dsimp only [A];positivity
  have B0:0≤B:=by dsimp only [B];positivity
  let R:=max (max R₀ R₁) (max (max Rlam (μ*max Rp Rl)) (κ*max 1 C₀))
  have pR:R₀≤R:=(le_max_left _ _).trans (le_max_left _ _)
  have gR:R₁≤R:=(le_max_right _ _).trans (le_max_left _ _)
  have lR:Rlam≤R:=(le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have cR:μ*max Rp Rl≤R:=(le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have mR:κ*max 1 C₀≤R:=(le_max_right _ _).trans (le_max_right _ _)
  have R1:1≤R:=hR₀.trans pR
  refine ⟨R,R1,prod.trans pR,cut.trans pR,κ,kp,A,A0,B,B0,K,K0,T,T0,?_⟩
  intro x hx
  let r:=‖x‖
  have r0:0<r:=zero_lt_one.trans (R1.trans_lt hx)
  have Lr:r/κ≤Λ x:=by
    have q:=rlam r (lR.trans hx.le) x rfl
    change 1/κ≤Λ x/r at q
    have z:=(le_div_iff₀ r0).1 q
    simpa only [one_div,one_mul,mul_comm,div_eq_mul_inv] using z
  have CL:max 1 C₀≤Λ x:=
    ((le_div_iff₀ kp).2 (by simpa only [mul_comm] using mR.trans hx.le)).trans Lr
  have L1:1≤Λ x:=(le_max_left _ _).trans CL
  have lp:0<Λ x:=zero_lt_one.trans_le L1
  let y:=μ⁻¹ • x
  have yx:μ • y=x:=by dsimp only [y];rw [smul_smul,mul_inv_cancel₀ mp.ne',one_smul]
  have yxD:D.sameADMMass • y=x:=yx
  have yr:‖y‖=r/μ:=by
    dsimp only [y,r]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr mp),div_eq_mul_inv,mul_comm]
  have my:max Rp Rl<‖y‖:=by
    rw [yr]
    exact (lt_div_iff₀ mp).2 (by simpa only [mul_comm] using cR.trans_lt hx)
  have yR:Rp<‖y‖:=(le_max_left _ _).trans_lt my
  have y1:1≤‖y‖:=Rp1.trans yR.le
  have y0:0<‖y‖:=zero_lt_one.trans_le y1
  have pj:=pcs y yR
  have j : |p x-‖y‖|≤J*(1+Real.log ‖y‖) ∧
      |b x|≤J*(1+Real.log ‖y‖) ∧
      |(actualWeakErnstC E Φ x).re|≤J ∧ |(actualWeakErnstC E Φ x).im|≤J:=by
    rcases pj with ⟨p',b',a',j',_⟩
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [p,actualWeakErnstP,actualWeakErnstU,yxD] using p'
    · simpa only [b,actualWeakErnstP,actualWeakErnstU,yxD] using b'
    · simpa only [actualWeakErnstC,actualWeakErnstU,yxD,one_mul] using a'
    · simpa only [actualWeakErnstC,actualWeakErnstU,yxD,one_mul] using j'
  have jsmall : J*(1+Real.log ‖y‖)≤(1/2)*‖y‖:=by
    have sl : J*((1+Real.log ‖y‖)/‖y‖)≤1/2 :=
      jlog (‖y‖) ((le_max_right _ _).trans my.le)
    apply (div_le_iff₀ y0).1
    rw [mul_div_assoc]
    exact sl
  have p0:0≤p x:=by linarith only [(abs_le.mp j.1).1,jsmall,y0]
  have u0:0≤u x:=by dsimp only [u];positivity
  have uA:u x≤A:=by
    dsimp only [A,u]
    have v (z:ℝ) (h:|z|≤J) : z^2≤J^2:=by
      rw [←sq_abs z]
      exact (sq_le_sq₀ (abs_nonneg _) J0).2 h
    linarith only [v _ j.2.2.1,v _ j.2.2.2]
  have bB:(b x)^2≤B*Λ x:=by
    have bound:|b x|≤2*J*Real.sqrt ‖y‖:=j.2.1.trans (by
      simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left (c30rTod5_logBudgetSqrt _ y1) J0)
    calc
      _=(|b x|)^2:=(sq_abs _).symm
      _≤(2*J*Real.sqrt ‖y‖)^2:=(sq_le_sq₀ (abs_nonneg _) (by positivity)).2 bound
      _=4*J^2*‖y‖:=by
        calc
          _=4*J^2*(Real.sqrt ‖y‖)^2:=by ring
          _=_:=by rw [Real.sq_sqrt y0.le]
      _=B*(r/κ):=by rw [yr];dsimp only [B,κ];field_simp [mp.ne'] <;> ring
      _≤B*Λ x:=mul_le_mul_of_nonneg_left Lr B0
  obtain ⟨fp,qp,_⟩:=pos x (pR.trans_lt hx)
  have q:0<1-f x:=by
    change 0<1+C.metric (Z x) 0 0 at qp
    simpa only [f,sub_neg_eq_add] using qp
  have up:U x≠0:=by
    intro h
    have : Λ x=0:=by simp only [Λ,h,map_zero,div_zero,Real.sqrt_zero]
    exact lp.ne' this
  have Dp : 0<Complex.normSq (U x):=Complex.normSq_pos.mpr up
  have actual:=(actualOuter_same_ernst_pressure_formulae_equal_metric_Killing_norm_and_lapse C ψ τ x) up
  have Lsq:(Λ x)^2=f x/Complex.normSq (U x):=Real.sq_sqrt (div_nonneg fp.le Dp.le)
  have mr:m x=p x+1-u x/2:=rfl
  have law:(Λ x)^2=(p x)^2+(b x)^2+u x-1:=by
    calc
      _=f x/Complex.normSq (U x):=Lsq
      _=actualOuterSamePhysicalLamSquare E Φ x:=actual.1.symm
      _=_:=by dsimp only [actualOuterSamePhysicalLamSquare,p,b,u];ring
  have mRead:m x=(1-f x)/(2*Complex.normSq (U x)):=actual.2
  have mGap:|m x-Λ x|≤C₀:=by
    rw [mr]
    exact c30rTod5_the_true_outer_projective_slots_bound_their_actual_cap_minus_optical_lapse
      (Λ x) (p x) (b x) (u x) A B L1 p0 u0 uA bB law
  have m2:m x≤2*Λ x:=by linarith only [(abs_le.mp mGap).2,(le_max_right _ _).trans CL]
  have m0:0<m x:=by rw [mRead];exact div_pos q (mul_pos (by norm_num) Dp)
  have ff:f x=(Λ x)^2*Complex.normSq (U x):=by
    rw [Lsq,div_mul_cancel₀ _ Dp.ne']
  have ar:a x=Λ x*(Complex.normSq (U x)/(1-f x)):=by
    change f x/((1-f x)*Λ x)=_
    rw [ff]
    field_simp [q.ne',lp.ne'] <;> ring
  have az:a x=Λ x/(2*m x):=by
    rw [ar,mRead]
    field_simp [q.ne',Dp.ne'] <;> ring
  have a0:(1/8:ℝ)≤a x:=by
    rw [az]
    exact (le_div_iff₀ (mul_pos (by norm_num) m0)).2 (by linarith only [m2,lp])
  exact ⟨⟨D.cutDomain x (cut.trans_lt (pR.trans_lt hx)),fp,q,up⟩,
    ⟨L1,Lr,p0,u0,uA,bB,law,mr⟩,⟨mRead,ar,a0⟩,geom x (gR.trans_lt hx)⟩

#print axioms c30rTod5_the_original_unscaled_harmonic_ernst_tail_already_supplies_its_every_optical_contact_background_slot
end
end EMClassification.Tod4

