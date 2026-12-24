import C30RTod6TheActualOldJacobiLapseReadsItsOwnSquaredNativeConormalOnTheVerySameUncutPhysicalEndRoof
import C30RSeatSpin.OriginalPhysicalTheActualFinalSectionNormalHasItsOriginalLapseExactlyFromItsSameCorotatingGraphClockAndPressureR3
import C30RSeatSpin.OriginalPhysicalTheSameUncutZeroGraphPaysItsCanonicalGaussLapseAndAllItsOriginalCountedTailsR2
import C30RSeatSpin.OriginalPhysicalTheSameZeroSharpAndFinalGaussMetricsHaveTheExactEvenRecoverableScaleOnTheOriginalGraphR4
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open ClassificationInput Tod3.Recovery Tod3.C30RSeatFlux Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

private theorem actualConormalScaleOC (g:Mat)(p:V)(c:ℝ)(cp:0<c)(gu:IsUnit g.det)(gs:g.transpose=g):
 -((actualFillingGraphShearedMetric (c • g) (fun i=>p i))⁻¹ 0 0)=c⁻¹*c30rTod5OwnMatrixConormalPressure (g,p):=by
 let v:=fun i:Ix3=>p i
 let M₀:=actualFillingGraphShearedMetric g v
 let C:=actualFillingHeightShear v
 have ms:actualFillingGraphShearedMetric (c • g) v=c • M₀:=by
   change 1 • (C.transpose*(c • g)*C)=c • (1 • (C.transpose*g*C))
   rw [one_smul,one_smul,Matrix.mul_smul,Matrix.smul_mul]
 have mu:IsUnit M₀.det:=((actualFilling_graph_shear_pressure_no_rescale g v gu).1).symm ▸ gu
 have gi:g⁻¹.transpose=g⁻¹:=by rw [Matrix.transpose_nonsing_inv,gs]
 have slot:(M₀⁻¹ 0 0)= -c30rTod5OwnMatrixConormalPressure (g,p):=by
   change (actualFillingGraphShearedMetric g v)⁻¹ 0 0=_
   rw [(actualFilling_actual_graph_shear_inverse_physical_slots g v gu gi).1]
   change g⁻¹ 0 0-2*(∑j:Ix3,g⁻¹ 0 j.succ*p j)+(∑i:Ix3,∑j:Ix3,g⁻¹ i.succ j.succ*p i*p j)=
     -(0-g⁻¹ 0 0+2*(∑j:Ix3,g⁻¹ 0 j.succ*p j)-(∑i:Ix3,∑j:Ix3,g⁻¹ i.succ j.succ*p i*p j))
   ring
 have mi:(c • M₀)⁻¹=c⁻¹ • M₀⁻¹:=Matrix.inv_smul' (A:=M₀) (Units.mk0 c cp.ne') mu
 change -((actualFillingGraphShearedMetric (c • g) v)⁻¹ 0 0)=_
 rw [ms,mi,Matrix.smul_apply,smul_eq_mul,slot,mul_neg,neg_neg]

private theorem actualZeroPhysicalWeightOC
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (one:N.a=1)(ea:N.electric=Qe.a)(eb:N.magnetic=Qe.b)(et:N.twist=Qe.ψ)
 (X:E→M)(z t:E)(leg:mfderiv NativeSpaceTimeModel STModel X z t=H.T (X z))
 (gap:c30rOriginalF H (X z)<1):
 let x:=X z
 let U:=(1-knActualRawPhysicalMarkedErnst H N x)/2
 let d:=Complex.normSq U
 let q:=1+H.g x (H.T x) (H.T x)
 let L:=c30rGlobalL Qe 0 x
 let R:=restMassActualNativeSpacetimeTensorPull X H.g
 let G:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe 0)
 let Mc:=actualOriginalEndClockFreeWrittenAmbient R (fun _=>t) (fun _=>U) z
 0<q ∧ U≠0 ∧ 0<L ∧ L=d/q ∧ Mc=L^(2/3:ℝ) • G z:=by
 intro x U d q L R G Mc
 let D:=actualPhysicalD H Qe.a Qe.b Qe.ψ 0 x
 let J:=mfderiv NativeSpaceTimeModel STModel X z
 let T:=H.T x
 let A:=H.g x
 have hf:c30rOriginalF H x= -(A T T):=rfl
 have qp:0<q:=by change 0<1+A T T;rw [show X z=x from rfl,hf] at gap;linarith
 have dp:0<D:=by
   have h:=c30rPhysicalDenominator_interval_floor Qe 0 le_rfl zero_le_one x
     (c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Qe x gap)
   exact (sq_pos_of_pos h.1).trans_le h.2.2.1
 have lam:c30rSourceLambda (0:ℝ)=1:=by norm_num [c30rSourceLambda]
 have leq:L=D/q:=by
   change D/(sharpQ (c30rSourceLambda 0) (c30rOriginalF H x))=D/q
   rw [lam,hf];simp [sharpQ,q,A,T,sub_neg_eq_add]
 have lp:0<L:=leq.symm ▸ div_pos dp qp
 have ern:knActualRawPhysicalMarkedErnst H N x=actualPhysicalErnst H Qe.a Qe.b Qe.ψ x:=by
   apply Complex.ext <;> simp [knActualRawPhysicalMarkedErnst,actualPhysicalErnst,one,ea,eb,et,pow_two,Complex.mul_re,Complex.mul_im]
 have dval:D=d:=by
   change D=Complex.normSq ((1-knActualRawPhysicalMarkedErnst H N x)/2)
   rw [ern];change Complex.normSq (denominator ((1-actualPhysicalErnst H Qe.a Qe.b Qe.ψ x)/2) ((0:ℝ):ℂ))=_
   simp [denominator]
 have coef:c30rRankWeight H 0 x=(2+A T T)/q^2:=by
   change sharpC (c30rSourceLambda 0) (c30rOriginalF H x)/(sharpQ (c30rSourceLambda 0) (c30rOriginalF H x))^2=_
   rw [lam,hf];simp [sharpC,sharpQ,q,A,T,sub_neg_eq_add]
 have cancel:L^(2/3:ℝ)*L^(-(2/3):ℝ)=1:=by rw [←Real.rpow_add lp,add_neg_cancel,Real.rpow_zero]
 have pair(u v:E):chartB R z u v=A (J u) (J v):=
   c30rTod5_the_native_four_tensor_of_the_actual_physical_writer_pairs_every_original_tangent X H.g z u v
 have ts:J t=T:=leg
 refine ⟨qp,Complex.normSq_pos.mp (show 0<d by rw [←dval];exact dp),lp,leq.trans (congrArg (fun a:ℝ=>a/q) dval),?_⟩
 ext i j
 change nativeOriginalEndCylinderRankForm (chartB R z) t d (eAxis i) (eAxis j)=
    L^(2/3:ℝ)*c30rGlobalSharpTensor Qe 0 x (J (eAxis i)) (J (eAxis j))
 rw [the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression]
 simp only [pair,ts]
 have sharp:=c30rGlobalSharpEval Qe 0 x (J (eAxis i)) (J (eAxis j))
 rw [coef] at sharp
 rw [sharp]
 change d*(A (J (eAxis i)) (J (eAxis j))-((2+A T T)/q^2)*A T (J (eAxis i))*A T (J (eAxis j)))=
     L^(2/3:ℝ)*((L^(-(2/3):ℝ)*D)*(A (J (eAxis i)) (J (eAxis j))-((2+A T T)/q^2)*(A T (J (eAxis i))*A T (J (eAxis j)))))
 rw [←mul_assoc,←mul_assoc,cancel,one_mul,dval];ring

/-- The positive physical lapse of the already constructed final Gauss
section, on its own tilted end graph, uses the true sharp pressure and
the precise Ernst weight L^(-2/3). -/
theorem c30rTod6_the_actual_final_Gauss_lapse_on_its_own_true_moving_extreme_section_has_the_precise_weighted_sharp_conormal_square
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (one:N.a=1)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (u:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1)
    (X:E→M)(q:V→Q)(w:V→ℝ)(t:E)(U:Set V)(Uo:IsOpen U)(x:V)(xu:x∈U):
    letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    let σ:=fun p:Q=>N.product (u p,p)
    let κ:=fun p:Q=>(σ p).val
    let j:=actualGraphTiltedRepackImmersion w
    let z:=j x
    let G:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe 0)
    let p:V:=(actualGraphFullJetDisplay w x).2.2
    let nn:=c30rTod2ActualFinalCanonicalGaussKillingLapse N Qe u (q x)
    ContMDiff CutModel RModel ∞ u→(∀p,c30rZeroPhysicalGraphLaw N Qe p (c30rNativeHeight H u p))→
    ContDiffOn ℝ ∞ w U→ContMDiffAt NativeSpaceTimeModel STModel ∞ X z→
    (∀y∈U,X (j y)=κ (q y))→(G z).transpose=G z→IsUnit (G z).det→
    mfderiv NativeSpaceTimeModel STModel X z t=H.T (X z)→
    0<nn ∧ c30rTod5OwnMatrixConormalPressure (G z,p)*nn^2=
       ((c30rGlobalL Qe 0 (X z))^(-(2/3):ℝ)*(t 0-∑i:Ix3,p i*t i.succ))^2:=by
  letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  intro σ κ j z G p nn us law ws xs event sym gu push
  obtain ⟨ss,sec,unit,orth,positive,nread⟩:=c30rTod2_the_same_final_Gauss_normal_reads_the_exact_scaled_native_lapse_of_its_original_zero_graph N Qe one qa qb qψ u gap us law
  have place:X z=κ (q x):=event x xu
  have doc:X z∈H.outside:=place ▸ (σ (q x)).property
  have place' : X z = (σ (q x)).val := place
  have qs:=c30rTod5_the_same_literal_positive_old_graph_event_recovers_its_smooth_original_orbit_read_from_its_own_product_inverse
    N u X w q U Uo x xu ws xs event
  have eq:X∘j=ᶠ[𝓝 x]κ∘q:=(Uo.eventually_mem xu).mono event
  have dw: DifferentiableAt ℝ w x:=((ws.contDiffAt (Uo.mem_nhds xu)).differentiableAt (by simp))
  have dj:DifferentiableAt ℝ j x:=actualAxisRepack.symm.differentiableAt.comp x (dw.prodMk differentiableAt_id)
  have dm:HasMFDerivAt CutModel NativeSpaceTimeModel j x (fderiv ℝ j x):=dj.hasFDerivAt.hasMFDerivAt
  have ds:MDifferentiableAt CutModel STModel κ (q x):=((contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss).contMDiffAt.mdifferentiableAt (by simp)
  let J:=mfderiv NativeSpaceTimeModel STModel X z
  have joins:J.comp (fderiv ℝ j x)=(mfderiv CutModel STModel κ (q x)).comp (mfderiv CutModel CutModel q x):=
    (((xs.mdifferentiableAt (by simp)).hasMFDerivAt.comp x dm).congr_of_eventuallyEq eq.symm).mfderiv.symm.trans
       (ds.hasMFDerivAt.comp x (qs.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have cols(i:Ix3):∃v:TangentSpace CutModel (q x),J (eAxis i.succ+p i • eAxis 0)=mfderiv CutModel STModel κ (q x) v:=by
    refine ⟨mfderiv CutModel CutModel q x (endUnitAxis i),?_⟩
    have fd:=congrArg (fun A:V→L[ℝ]E=>A (endUnitAxis i)) joins
    have av:fderiv ℝ j x (endUnitAxis i)=eAxis i.succ+p i • eAxis 0:=by
      rw [actualGraph_same_tilted_repack_immersion_true_differential w x (endUnitAxis i) dw]
      apply actualAxisRepack.injective
      rw [actualAxisRepack.apply_symm_apply,map_add,map_smul]
      apply Prod.ext
      · change fderiv ℝ w x (endUnitAxis i)=(eAxis i.succ) 0+p i*(eAxis 0) 0
        simp [eAxis,Fin.succ_ne_zero,Ne.symm]
        change (fderiv ℝ w x) (endUnitAxis i) = (fderiv ℝ w x) ((EuclideanSpace.basisFun Ix3 ℝ) i)
        rw [endUnitAxis_basis]
      · ext k
        change (endUnitAxis i) k=(eAxis i.succ) k.succ+p i*(eAxis 0) k.succ
        by_cases hk : i=k <;> simp [endUnitAxis,eAxis,hk,eq_comm]
    change J (fderiv ℝ j x (endUnitAxis i)) = mfderiv CutModel STModel κ (q x) (mfderiv CutModel CutModel q x (endUnitAxis i)) at fd
    rwa [av] at fd
  let yy:=X z
  let d:=Complex.normSq ((1-knActualRawPhysicalMarkedErnst H N yy)/2)
  let q₀:=1+H.g yy (H.T yy) (H.T yy)
  let L:=c30rGlobalL Qe 0 yy
  let c:=L^(2/3:ℝ)
  let R:=restMassActualNativeSpacetimeTensorPull X H.g
  let Mc:=actualOriginalEndClockFreeWrittenAmbient R (fun _=>t) (fun _=>(1-knActualRawPhysicalMarkedErnst H N yy)/2) z
  obtain ⟨qp,un,lp,leq,mat⟩:=actualZeroPhysicalWeightOC N Qe one qa qb qψ X z t push (gap yy doc)
  have cp:0<c:=Real.rpow_pos_of_pos lp _
  have mu:IsUnit Mc.det:=by
    change IsUnit ((actualOriginalEndClockFreeWrittenAmbient R (fun _=>t) (fun _=>(1-knActualRawPhysicalMarkedErnst H N yy)/2) z).det)
    rw [mat,Matrix.det_smul]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ cp.ne')).mul gu
  let nu:=c30rTod5SamePhysicalCanonicalFinalNormal N Qe u
  have sameT : (H.T (X z):E) = (H.T (σ (q x)).val:E) :=
    congrArg (fun y:M=>(H.T y:E)) place'
  have sameQ : (1+H.g (X z) (H.T (X z)) (H.T (X z))) =
    1+H.g (σ (q x)).val (H.T (σ (q x)).val) (H.T (σ (q x)).val) :=
    congrArg (fun y:M=>1+H.g y (H.T y) (H.T y)) place'
  have posQ : 0 < 1+H.g (σ (q x)).val (H.T (σ (q x)).val) (H.T (σ (q x)).val) := qp.trans_eq sameQ
  have hsq:=the_actual_final_section_Killing_lapse_of_its_same_original_unit_normal_is_the_true_sheared_clock_leg_times_the_original_Ernst_factor
    N σ (q x) (nu (q x)) X z t (fun i=>p i) sec ss place (by rw [one,inv_one,one_smul];exact push.trans sameT)
    (by simpa only [←place'] using un) (by rw [one,inv_one,one_smul];exact posQ.ne')
    (by simpa only [←place'] using mu) (unit _) (orth _) cols
  have invSlot: -((actualFillingGraphShearedMetric Mc (fun i=>p i))⁻¹ 0 0)=c⁻¹*c30rTod5OwnMatrixConormalPressure (G z,p):=by
    change -((actualFillingGraphShearedMetric (actualOriginalEndClockFreeWrittenAmbient R _ _ z) (fun i=>p i))⁻¹ 0 0)=_
    rw [mat];exact actualConormalScaleOC _ _ c cp gu sym
  have rel:(c⁻¹*c30rTod5OwnMatrixConormalPressure (G z,p))*nn^2=
     ((q₀/d)*(t 0-∑i:Ix3,p i*t i.succ))^2:=by
    rw [←invSlot]
    simp only [one,inv_one,one_smul] at hsq
    have er : (1-knActualRawPhysicalMarkedErnst H N (σ (q x)).val)/2 = (1-knActualRawPhysicalMarkedErnst H N yy)/2 := by rw [←place']
    have qr : 1+H.g (σ (q x)).val (H.T (σ (q x)).val) (H.T (σ (q x)).val)=q₀ := by rw [←place']
    rw [er,qr] at hsq
    have nd:nn= -(knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ (σ (q x)).val (nu (q x))
       (N.a⁻¹ • H.T (σ (q x)).val)):=rfl
    rw [one,inv_one,one_smul] at nd
    rw [nd]
    change -(actualFillingGraphShearedMetric Mc (fun i=>p i))⁻¹ 0 0 *
     (-(knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ (σ (q x)).val (nu (q x)) (H.T (σ (q x)).val)))^2 =
     (q₀/d*(t 0-∑i:Ix3,p i*t i.succ))^2 at hsq
    exact hsq
  have fac:q₀/d=L⁻¹:=by change L=d/q₀ at leq;rw [leq,inv_div]
  let U₁:=t 0-∑i:Ix3,p i*t i.succ
  have num:c*(L⁻¹*U₁)^2=(L^(-(2/3):ℝ)*U₁)^2:=by
    dsimp only [c];rw [mul_pow,mul_pow,←mul_assoc]
    congr 1
    have lpos : 0<L := lp
    rw [←Real.rpow_neg_one L,pow_two,pow_two,←Real.rpow_add lpos,←Real.rpow_add lpos,←Real.rpow_add lpos]
    norm_num
  refine ⟨(nread (q x)).2.1,?_⟩
  calc
    _=c*((c⁻¹*c30rTod5OwnMatrixConormalPressure (G z,p))*nn^2):=by rw [←mul_assoc,←mul_assoc,mul_inv_cancel₀ cp.ne',one_mul]
    _=c*(L⁻¹*U₁)^2:=by rw [rel,fac]
    _=_:=num
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_final_Gauss_lapse_on_its_own_true_moving_extreme_section_has_the_precise_weighted_sharp_conormal_square
