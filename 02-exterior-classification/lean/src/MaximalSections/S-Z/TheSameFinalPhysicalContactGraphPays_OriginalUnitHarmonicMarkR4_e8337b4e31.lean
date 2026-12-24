import C30RTod5TheUnscaledOriginalHarmonicErnstAndADMWordsSupplyItsOwnOpticalContactTailR5
import C30RTod5TheSameZeroSharpGraphConormalPaysItsExactOpticalPressureAndTrueDensitizedRowsR2
import C30RTod5TheAlreadyChosenUnitHarmonicEndReadsItsTrueZeroSharpMatrixAndTheSameNativeClockTransitionR3
import TOD4_TOD5_GRAPH_ACTUAL_ORIGINAL_ORBIT_NEAR_FLAT_MATRIX_POSITIVE_CHAMBER_R4
import C30RSeatHorizontalSharpLimit

namespace EMClassification.Tod4
open Set Filter Function Matrix C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux Tod3.RestNewton
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000

private theorem c30rTod5_sameActualStationaryPressureAtFixedClock
    (B G:R4)(v p:Ix3→ℝ)(J:Matrix Ix3 Ix3 ℝ)
    (j:IsUnit J.det)(g:IsUnit G.det)(gs:G.transpose=G)
    (same:B=(actualFillingStationaryBlock J).transpose*G*actualFillingStationaryBlock J)
    (slope:v=J.transpose *ᵥ p):
    stationaryGraphPressure (fun _=>B) (fun _=>v) 0=
      stationaryGraphPressure (fun _=>G) (fun _=>p) 0:=by
  let C:=actualFillingStationaryBlock J
  let K:=actualFillingStationaryBlock J⁻¹
  let X:=G⁻¹
  let a:=actualFillingTimeGraphConormal p
  let b:=actualFillingTimeGraphConormal v
  have ck:C*K=1:=by
    change actualFillingStationaryBlock J*actualFillingStationaryBlock J⁻¹=1
    rw [actualFilling_stationary_block_product,Matrix.mul_nonsing_inv _ j,actualFilling_stationary_block_one]
  have cs:b=C.transpose *ᵥ a:=by
    dsimp only [b,a,C]
    rw [slope,actualFilling_stationary_block_conormal_pull_same]
  have binv:B⁻¹=K*X*K.transpose:=by
    rw [same]
    exact actualFilling_stationary_written_inverse_pull J G j g
  have ss:X.transpose=X:=by dsimp only [X];rw [Matrix.transpose_nonsing_inv,gs]
  have bs:(B⁻¹).transpose=B⁻¹:=by
    rw [binv,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,ss,mul_assoc]
  calc
    _= -(b ⬝ᵥ (B⁻¹ *ᵥ b)):=
      actualFilling_true_pressure_same_full_conormal_quadratic (fun _=>B) (fun _=>v) 0 bs
    _= -(a ⬝ᵥ (X *ᵥ a)):=by rw [cs,binv];exact (actualFilling_stationary_norm_pressure_transport C K X a ck).2
    _=_:= (actualFilling_true_pressure_same_full_conormal_quadratic (fun _=>G) (fun _=>p) 0 ss).symm

variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}
local notation "Q" => C30RBase H

/-- The same final, genuinely solved zero-parameter graph has a single
height constant at infinity. It is the actual height in the original
harmonic chart, not a scalar obtained from a new exterior solution.
The physical contact cap is consumed in its own true pressure units. -/
theorem c30rTod5_the_actual_final_zero_contact_section_has_its_one_height_limit_and_true_unscaled_half_order_first_jet_on_the_same_harmonic_chart
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(mp:0<N.sameADMMass)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (k:OpenPartialHomeomorph Q SpaceModel)(e:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(b:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k e b)
    (u:Q→ℝ) :
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ContMDiff CutModel RModel ∞ u→
    (∀q:Q,c30rZeroPhysicalGraphLaw N Qe q (c30rNativeHeight H u q))→
    ∃vInf:ℝ,RestActualExteriorFirstJetRate (fun x=>u (k.symm x)-vInf) (1/2:ℝ):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro uS law
  obtain ⟨R₀,_,metric⟩:=
    c30rTod5_the_same_unit_harmonic_mark_reads_the_actual_zero_sharp_matrix_in_its_unscaled_optical_data
      N Qe unit qa qb qψ k e b AF
  obtain ⟨rk,rkb,rkp,rkc,kt,ks,kS,kI,cut⟩:=AF
  let C:=N.A.toPhysicalChart
  let ψ:=restMassActualOriginalHarmonicTwist H N.twist N.a N.a0 N.m N.A.inverseChart
  let Z:=restTimeWrittenSlice τ
  let E:=fun x=>C.ernst ψ (Z x)
  let Φ:=fun x=>C.complexPotential (Z x)
  let U:=actualWeakErnstU E
  let f:=fun x=> -C.metric (Z x) 0 0
  let d:=fun x=>Complex.normSq (U x)
  let L:=fun x=>d x/(1-f x)
  let Λ:=fun x=>Real.sqrt (f x/d x)
  let p:=fun x=>(actualWeakErnstP E x).re
  let bim:=fun x=> -(actualWeakErnstP E x).im
  let a:=fun x=>(actualWeakErnstC E Φ x).re^2+(actualWeakErnstC E Φ x).im^2
  let m:=actualOuterSamePhysicalMassCeiling E Φ
  let γ:=fun x=>restActualPhysicalOrbitMetric C.metric (Z x)
  let θ:=fun x=>restActualPhysicalOrbitShift C.metric (Z x)
  let G:SpaceModel→Matrix Ix3 Ix3 ℝ:=fun x i j=>γ x i j/(Λ x)^2
  let σ:=fun x=>f x/((1-f x)*Λ x)
  let v:=u∘k.symm
  let vD:=fun x i=>fderiv ℝ v x (endUnitAxis i)
  let X:=fun w:SpaceTimeModel=>(restMassActualProductChartRead N.product k 1 w).val
  let B:=fun x=>horizontalSharpMetric (C.metric (Z x)) (frameUnit 0) 1 ((L x)^(-(2/3):ℝ)*d x)
  let P:=fun x=>stationaryGraphPressure (fun _=>B x) (fun _=>vD x) 0
  let Nopt:=fun x=>c30rScaledPhysicalLapse 0 (L x) (P x)
  let w:=fun x=>Nopt x/Λ x
  let V:=fun x=>(Λ x*L x) • (vD x+θ x)
  let raised:=fun x=>((Λ x)^2) • ((γ x)⁻¹ *ᵥ V x)
  obtain ⟨R₁,hR₁,_,_,κ,κp,A,A0,W,W0,K,K0,T,T0,back⟩:=
    c30rTod5_the_original_unscaled_harmonic_ernst_tail_already_supplies_its_every_optical_contact_background_slot H τ N mp
  obtain ⟨Rγ,Cγ,Cγ0,γray⟩:=rest_actual_same_physical_orbit_gamma_log_first_jet N.critical N.cutDomain
  let R:=max (max R₀ R₁) (max rk (max Rγ (6*Cγ)))
  have r0:R₀≤R:=(le_max_left _ _).trans (le_max_left _ _)
  have r1:R₁≤R:=(le_max_right _ _).trans (le_max_left _ _)
  have R1:1≤R:=hR₁.trans r1
  have kr:rk≤R:=(le_max_left _ _).trans (le_max_right _ _)
  have rr:Rγ≤R:=(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have gr:6*Cγ≤R:=(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ktail(x:SpaceModel)(hx:R<‖x‖):x∈k.target:=by rw [kt];exact kr.trans_lt hx
  have vS:ContDiffOn ℝ ∞ v k.target:=contMDiffOn_iff_contDiffOn.mp (uS.comp_contMDiffOn kI)
  have slots(x:SpaceModel)(hx:R<‖x‖):
      1≤Λ x ∧ ‖x‖/κ≤Λ x ∧ 0≤p x ∧ 0≤a x ∧ a x≤A ∧ (bim x)^2≤W*Λ x ∧
      (Λ x)^2=(p x)^2+(bim x)^2+a x-1 ∧ m x=p x+1-a x/2:=
    (back x (r1.trans_lt hx)).2.1
  have graph(x:SpaceModel)(hx:R<‖x‖):
      0<w x ∧ Nopt x=Λ x*w x ∧ Nopt x≤m x ∧
      (∀ i j,G x i j=G x j i) ∧ (∀ a:Ix3→ℝ,0≤a ⬝ᵥ (G x *ᵥ a)) ∧
      (∀ i,0<G x i i) ∧ (∀ i,G x i i≤K/‖x‖^2) ∧ G x *ᵥ raised x=V x ∧
      (1-V x ⬝ᵥ raised x)*(w x)^2=1 ∧ (1/8:ℝ)≤σ x ∧
      (∀ i,|θ x i|≤T*‖x‖^(-(3/2):ℝ)) ∧
      (∀i,V x i=σ x*((fderiv ℝ v x) (endUnitAxis i)+θ x i)):=by
    let y:=k.symm x
    let c:=extChartAt CutModel y
    let z:=c30rModelCenter H y
    let h:=c30rNativeHeight H u y
    let zh:=c30rHeightPoint h z
    let z₀:=actualAxisRepack.symm (0,z)
    let Gh:=c30rGSharpFromOriginal N Qe y 0
    let F:=c∘k.symm
    let J:=actualSpatialTransferMatrix (fderiv ℝ F x)
    let S:=actualFillingStationaryBlock J
    have xx:=ktail x hx
    have xx0:x≠0:=norm_ne_zero_iff.mp (zero_lt_one.trans (R1.trans_lt hx)).ne'
    have yc:y∈c.source:=mem_extChartAt_source y
    have F0:F x=z:=rfl
    obtain ⟨Fd,J1,cross⟩:=
      c30rTod5_the_actual_unit_harmonic_writer_and_each_real_native_room_have_the_same_sharp_tensor_at_every_time
        N Qe unit k y x xx xx0 kS kI yc
    obtain ⟨ff,Lread,exactB⟩:=metric x (r0.trans_lt hx)
    have write:B x=S.transpose*Gh z₀*S:=exactB.symm.trans (cross 0 0)
    have zs:c30rInsideSource H y z₀:=by
      change (actualAxisRepack (actualAxisRepack.symm (0,z))).2∈c.target
      have cz:c y=z:=F0
      simpa only [ContinuousLinearEquiv.apply_symm_apply,cz] using c.map_source yc
    have move:zh=z₀+h z • eAxis 0:=c30rHeight_shift_of_zero h z
    have srcL:c30rSourceL N Qe y 0 zh=L x:=by
      rw [move,(c30rTrueSourceScalarFlow N Qe y z₀ zs (h z) 0).1]
      have atZero:c30rSourceRoom N y z₀=(N.product (0,y)).val:=by
        unfold c30rSourceRoom
        rw [ContinuousLinearEquiv.apply_symm_apply]
        change (N.product (0,c.symm (c y))).val=_
        rw [c.left_inv yc]
      change c30rGlobalL Qe 0 (c30rSourceRoom N y z₀)=_
      rw [atZero]
      exact Lread
    have sameG:Gh zh=Gh z₀:=by
      rw [move]
      exact (c30rTrueSourceScalarFlow N Qe y z₀ zs (h z) 0).2
    have zz:c30rHeightSlope h zh=(fun i=>fderiv ℝ h z (endUnitAxis i)):=by
      funext i
      unfold c30rHeightSlope
      rw [c30rHeightPoint_spatial]
    have hp:0<stationaryGraphPressure Gh (c30rHeightSlope h) zh:=(law y).2.2.2.1
    have uj:IsUnit (Gh zh).det:=c30rPressure_forces_metric_nonsingular Gh _ _ hp
    have Pn:stationaryGraphPressure Gh (c30rHeightSlope h) zh=
        stationaryGraphPressure (fun _=>Gh z₀) (fun _ i=>fderiv ℝ h z (endUnitAxis i)) 0:=by
      unfold stationaryGraphPressure
      rw [sameG,zz]
    have hS:ContDiffAt ℝ ∞ h z:=by
      have inv:ContMDiffAt CutModel CutModel ∞ c.symm z:=
        (contMDiffOn_extChartAt_symm (I:=CutModel) (n:=∞) y).contMDiffAt ((isOpen_extChartAt_target y).mem_nhds (c.map_source yc))
      exact contMDiffAt_iff_contDiffAt.mp (uS.contMDiffAt.comp z inv)
    have uv:v=ᶠ[𝓝 x](h∘F):=by
      have s0:ContinuousAt k.symm x:=k.symm.continuousAt xx
      filter_upwards [s0 ((isOpen_extChartAt_source y).mem_nhds yc)] with q qq
      change u (k.symm q)=u (c.symm (c (k.symm q)))
      rw [c.left_inv qq]
    have ds:vD x=J.transpose *ᵥ (fun i=>fderiv ℝ h z (endUnitAxis i)):=by
      funext i
      have d1:DifferentiableAt ℝ h (F x):=F0.symm ▸ hS.differentiableAt (by simp)
      change fderiv ℝ v x (endUnitAxis i)=∑j:Ix3,J j i*fderiv ℝ h z (endUnitAxis j)
      rw [uv.fderiv_eq,(d1.hasFDerivAt.comp x (Fd.differentiableAt (by simp)).hasFDerivAt).fderiv]
      change fderiv ℝ h (F x) ((fderiv ℝ F x) (endUnitAxis i))=_
      rw [F0]
      conv_lhs => rw [←sum_smul_endUnitAxis ((fderiv ℝ F x) (endUnitAxis i))]
      simp only [map_sum,map_smul,smul_eq_mul,J,actual_spatial_transfer_axis]
    have eqP:P x=stationaryGraphPressure Gh (c30rHeightSlope h) zh:=
      (c30rTod5_sameActualStationaryPressureAtFixedClock (B x) (Gh z₀) (vD x) _ J J1
        (sameG ▸ uj) (c30rPhysicalSharp_symmetric N Qe y 0 z₀) write ds).trans Pn.symm
    have p0:0<P x:=eqP.symm ▸ hp
    have lp:0<L x:=srcL ▸ (law y).2.1
    have b0:=back x (r1.trans_lt hx)
    have pos:f x>0:=b0.1.2.1
    have f1:f x<1:=sub_pos.mp b0.1.2.2.1
    have d0:0<d x:=Complex.normSq_pos.mpr b0.1.2.2.2
    have gs:(C.metric (Z x)).transpose=C.metric (Z x):=C.symmetric _
    have gn:(C.metric (Z x)).det<0:=C.negativeDet _ b0.1.1
    have gp:0<(γ x).det:=rest_actual_same_orbit_metric_determinant_positive C.metric (Z x) pos gn gs
    have old:=rest_actual_orbit_block_is_the_same_physical_metric C.metric (Z x) (neg_ne_zero.mp pos.ne') gs
    change C.metric (Z x)=normRestStationaryCovariant (f x) (γ x) (θ x) at old
    have opt:=
      c30rTod5_the_actual_zero_sharp_graph_conormal_reads_its_own_unscaled_optical_pressure_and_density_rows
        (f x) (d x) (γ x) (θ x) (vD x) pos f1 d0 gp
    have gs0:(G x)=(Λ x^2)⁻¹ • γ x:=by
      ext i j
      simp [G,div_eq_mul_inv,mul_comm]
    have po :
        G x *ᵥ raised x=V x ∧ 0<w x ∧ Nopt x=Λ x*w x ∧ (1-V x ⬝ᵥ raised x)*(w x)^2=1:=by
      have press:0<stationaryGraphPressure
          (fun _=>horizontalSharpMetric (normRestStationaryCovariant (f x) (γ x) (θ x))
            (frameUnit 0) 1 ((L x)^(-(2/3):ℝ)*d x)) (fun _=>vD x) 0:=by
        rw [←old]
        exact p0
      have oldneg:(normRestStationaryCovariant (f x) (γ x) (θ x)).det<0:=by
        rw [←old]
        exact gn
      have hout:=(opt ((congrArg Matrix.transpose old.symm).trans (gs.trans old)) oldneg press).2.1
      rw [←old] at hout
      rw [gs0]
      exact hout
    have cap:Nopt x≤m x:=by
      have hc:=(law y).2.2.2.2.2
      change (c30rSourceL N Qe y 0 zh)^(-(2/3):ℝ)*(-chartB Gh zh (stationaryGraphNormalCoord Gh (c30rHeightSlope h) zh) (eAxis 0))≤c30rLocalMassRead 0 (c30rSourceL N Qe y 0 zh) at hc
      have rawN:=c30rScaledPhysicalLapse_is_pairing Gh (c30rHeightSlope h) zh
        (c30rPhysicalSharp_symmetric N Qe y 0 zh) uj 0 (c30rSourceL N Qe y 0 zh) (law y).2.1
      have Nread:Nopt x=(L x)^(-(2/3):ℝ)*(-chartB Gh zh (stationaryGraphNormalCoord Gh (c30rHeightSlope h) zh) (eAxis 0)):=by
        have sq:Real.sqrt (1-(0:ℝ)^2)=1:=by norm_num
        simpa only [srcL,←eqP,sq,one_mul,Nopt] using rawN
      rw [srcL,←Nread] at hc
      have M:c30rLocalMassRead 0 (L x)=m x:=by
        have mr:m x=(1-f x)/(2*d x):=b0.2.2.1.1
        rw [mr]
        change (1+(0:ℝ))^2/(2*L x)=(1-f x)/(2*d x)
        dsimp only [L]
        field_simp [d0.ne',(sub_pos.mpr f1).ne'] <;> ring
      exact hc.trans_eq M
    have close(i j:Ix3):|(γ x) i j-(1:Matrix Ix3 Ix3 ℝ) i j|≤(1/6:ℝ):=by
      have rpos:0<‖x‖:=zero_lt_one.trans (R1.trans_lt hx)
      have hd:|(γ x) i j-(1:Matrix Ix3 Ix3 ℝ) i j|≤Cγ*((1+Real.log ‖x‖)/‖x‖^2):=by
        simpa only [γ,C,Z,restActualOrbitDelta,Matrix.one_apply] using (γray x (rr.trans_lt hx) i j).1
      refine hd.trans ?_
      calc
        _≤Cγ*(‖x‖/‖x‖^2):=mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by linarith only [Real.log_le_sub_one_of_pos rpos]) (sq_nonneg _)) Cγ0
        _=Cγ/‖x‖:=by field_simp [rpos.ne']
        _≤_ :=(div_le_iff₀ rpos).2 (by linarith only [gr.trans hx.le])
    have cov(v:Ix3→ℝ):0≤v ⬝ᵥ (G x *ᵥ v):=by
      rw [gs0,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
      refine mul_nonneg (by positivity) ?_
      have qq:=actualOuter_near_identity_inverse_has_uniform_positive_quadratic_form (γ x) close v
      exact (by positivity:0≤(1/2:ℝ)*∑i:Ix3,(v i)^2).trans qq
    have sy(i j:Ix3):G x i j=G x j i:=by
      change (f x*(C.metric (Z x)) i.succ j.succ+(C.metric (Z x)) 0 i.succ*(C.metric (Z x)) 0 j.succ)/(Λ x)^2=_
      have h:=congrArg (fun K:R4=>K j.succ i.succ) gs
      change (C.metric (Z x)) i.succ j.succ=(C.metric (Z x)) j.succ i.succ at h
      rw [h]
      change (f x*(C.metric (Z x)) j.succ i.succ+(C.metric (Z x)) 0 i.succ*(C.metric (Z x)) 0 j.succ)/(Λ x)^2=_
      rw [mul_comm ((C.metric (Z x)) 0 i.succ) ((C.metric (Z x)) 0 j.succ)]
      rfl
    have dg(i:Ix3):0<G x i i:=by
      have R:= (abs_le.mp (close i i)).1
      rw [Matrix.one_apply_eq] at R
      exact div_pos (by linarith only [R]) (sq_pos_of_pos (zero_lt_one.trans_le (slots x hx).1))
    have vc(i:Ix3):V x i=σ x*(fderiv ℝ v x (endUnitAxis i)+θ x i):=by
      change (Λ x*L x)*(vD x i+θ x i)=_
      have sr:σ x=Λ x*L x:=b0.2.2.1.2.1
      exact congrArg (fun s:ℝ=>s*(vD x i+θ x i)) sr.symm
    exact ⟨po.2.1,po.2.2.1,cap,sy,cov,dg,b0.2.2.2.1,po.1,po.2.2.2,b0.2.2.1.2.2,b0.2.2.2.2,vc⟩
  exact (c30rTod5_the_same_original_unscaled_optical_contact_height_owns_its_native_constant_first_jet_and_pressure_decay
    v Λ p bim a m Nopt w σ G V raised θ R κ A W K T R1 κp A0 W0 K0 T0
    (vS.mono ktail) slots graph).1

#print axioms c30rTod5_the_actual_final_zero_contact_section_has_its_one_height_limit_and_true_unscaled_half_order_first_jet_on_the_same_harmonic_chart
end
end EMClassification.Tod4

