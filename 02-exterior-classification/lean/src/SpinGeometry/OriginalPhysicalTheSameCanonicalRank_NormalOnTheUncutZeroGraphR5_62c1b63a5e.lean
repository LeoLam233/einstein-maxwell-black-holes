import C30RSeatSpin.OriginalPhysicalTheSameActualZeroGraphReadsTheM177MetricInItsOwnCanonicalRankRoomR3
import C30RSeatHorizontalRegisteredLapse
import C30RSeatHorizontalSpacelike
import TOD4_GRAPH_ACTUAL_TILTED_NATIVE_SHAPE_PRODUCER
import TOD2_FORWARD_KN_ACTUAL_THE_SINGLE_TRUE_FINAL_SECTION_NORMAL_AND_ORIGINAL_ADM_ERNS_T_MASS_REGISTER_THE_CONTACT_BOUND_AND_LAPSE_DERIVATIVES_ON_A_H34E87E1B1A_M154

/-! The M177 observer is explicitly the push of the original canonical
rank-room normal. In particular the contact scalar and the geometric
unit normal are from the very same endpoint height and Ernst gauge. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix Tod3.RestHarmonic Tod3.StationaryRicci
  Tod3.StationaryTransform Tod3.ChartCovariance Tod3.Recovery
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

def c30rTod5SamePhysicalCanonicalFinalNormal
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (u : C30RBase H→ℝ) (q : C30RBase H) : TVec (D.product (u q,q)).val :=
  let w := c30rNativeHeight H u q
  let z := c30rHeightPoint w (c30rModelCenter H q)
  mfderiv STModel STModel (c30rSourceRoom D q) z
    (c30rTrueRankedNormal D Q q 0 (c30rCanonicalHeightGauge D Q q 0 w) (c30rHeightSlope w) z)

theorem c30rTod5_the_same_original_rank_normal_is_the_actual_positive_contact_normal_and_pays_the_M177_spacelike_Gram
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (a1 : D.a=1) (ea : D.electric=Q.a) (eb : D.magnetic=Q.b) (eψ : D.twist=Q.ψ)
    (u : C30RBase H→ℝ) (subcritical : ∀ x∈H.outside,c30rOriginalF H x<1) :
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    let σ : C30RBase H→H.actualOutsideOpen := fun q=>D.product (u q,q)
    let κ : C30RBase H→M := fun q=>(σ q).val
    let ν := c30rTod5SamePhysicalCanonicalFinalNormal D Q u
    let met := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let N := fun q=> -met (κ q) (ν q) (D.a⁻¹ • H.T (κ q))
    let m := knActualOriginalCanonicalMassOfTheTrueHorizontalSection H D σ
    ContMDiff CutModel RModel ∞ u →
    (∀ q,c30rZeroPhysicalGraphLaw D Q q (c30rNativeHeight H u q)) →
    ContMDiff CutModel STModel ∞ σ ∧ (∀q,H.actualOrbitProjection (σ q)=q) ∧
      (∀q,met (κ q) (ν q) (ν q)= -1) ∧
      (∀q v,met (κ q) (ν q) (mfderiv CutModel STModel κ q v)=0) ∧
      (∀q v,v≠0→0<met (κ q) (mfderiv CutModel STModel κ q v) (mfderiv CutModel STModel κ q v)) ∧
      ∀q,
        let w := c30rNativeHeight H u q
        let z := c30rHeightPoint w (c30rModelCenter H q)
        let p := stationaryGraphPressure (c30rGSharpFromOriginal D Q q 0) (c30rHeightSlope w) z
        let L := c30rSourceL D Q q 0 z
        N q=L^(-(2/3):ℝ)*(Real.sqrt p)⁻¹ ∧ 0<N q ∧ N q≤m q := by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro σ κ ν met N m uc law
  let results := fun q : C30RBase H =>
    met (κ q) (ν q) (ν q)= -1 ∧
    (∀v,met (κ q) (ν q) (mfderiv CutModel STModel κ q v)=0) ∧
    (∀v,v≠0→0<met (κ q) (mfderiv CutModel STModel κ q v) (mfderiv CutModel STModel κ q v)) ∧
    let w := c30rNativeHeight H u q
    let z := c30rHeightPoint w (c30rModelCenter H q)
    let p := stationaryGraphPressure (c30rGSharpFromOriginal D Q q 0) (c30rHeightSlope w) z
    let L := c30rSourceL D Q q 0 z
    N q=L^(-(2/3):ℝ)*(Real.sqrt p)⁻¹ ∧ 0<N q ∧ N q≤m q
  have same (q : C30RBase H) : results q := by
    let e := extChartAt CutModel q
    let b := c30rModelCenter H q
    let w := c30rNativeHeight H u q
    let j := c30rHeightPoint w
    let z := j b
    let r := c30rSourceRoom D q
    let J : SpaceTimeModel→L[ℝ]SpaceTimeModel := mfderiv STModel STModel r z
    let x := r z
    let v := c30rCanonicalHeightGauge D Q q 0 w
    let A := c30rSourceRankField D Q q 0 v
    let G := c30rGSharpFromOriginal D Q q 0
    let f := c30rHeightSlope w
    let n := c30rTrueRankedNormal D Q q 0 v f z
    let L := c30rSourceL D Q q 0 z
    let P := stationaryGraphPressure G f z
    let d := c30rOriginalActiveD D Q q 0 z
    let U := c30rLocalGraphInSpacetime D q w
    let Dg := fderiv ℝ j b
    let h := c30rTrueInducedHorizontalGram D Q q 0 w b
    have s : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    have sourceq : q∈e.source := mem_extChartAt_source q
    have targetb : b∈e.target := e.map_source sourceq
    have zi : c30rInsideSource H q z := by
      change (actualAxisRepack (j b)).2∈e.target
      rw [c30rHeightPoint_spatial]
      exact targetb
    have event : x=κ q := c30rSourceRoom_reads_graph_event D q u
    have far : c30rOriginalF H x<1 := subcritical _ (D.product ((actualAxisRepack z).1,e.symm (actualAxisRepack z).2)).property
    have P0 : 0<P := (law q).2.2.2.1
    have L0 : 0<L := c30rTrueGlobalLPositive Q 0 s x far
    have ini : ContMDiffAt CutModel CutModel ∞ e.symm b :=
      (contMDiffOn_extChartAt_symm (I:=CutModel) (n:=∞) q).contMDiffAt ((isOpen_extChartAt_target q).mem_nhds targetb)
    have fin : ContMDiffAt CutModel CutModel ∞ e q :=
      contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using sourceq)
    have wS : ContDiffAt ℝ ∞ w b := contMDiffAt_iff_contDiffAt.mp (uc.contMDiffAt.comp b ini)
    have wd := wS.differentiableAt (by simp)
    have jp : HasFDerivAt j _ b := actualAxisRepack.symm.toContinuousLinearMap.hasFDerivAt.comp b
      (wd.hasFDerivAt.prodMk (hasFDerivAt_id b))
    have rS := c30rSourceRoomSmooth D q z zi
    have Uj : mfderiv CutModel STModel U b=J.comp Dg := by
      rw [show U=r∘j by rfl,mfderiv_comp b (rS.mdifferentiableAt (by simp)) jp.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv]
      rfl
    have κg : U∘e=ᶠ[𝓝 q]κ := by
      filter_upwards [(isOpen_extChartAt_source (I:=CutModel) q).eventually_mem sourceq] with y hy
      have idy:e.symm (e y)=y:=e.left_inv hy
      change (D.product ((actualAxisRepack (actualAxisRepack.symm (u (e.symm (e y)),e y))).1,
        e.symm (actualAxisRepack (actualAxisRepack.symm (u (e.symm (e y)),e y))).2)).val=_
      simp only [ContinuousLinearEquiv.apply_symm_apply,idy,κ,σ]
    let Pq : SpaceModel→L[ℝ] SpaceTimeModel := mfderiv CutModel STModel κ q
    let Eq₀ : SpaceModel→L[ℝ] SpaceModel := mfderiv CutModel CutModel e q
    have map (a : SpaceModel) : Pq a=J (Dg (Eq₀ a)) := by
      have fD : MDifferentiableAt CutModel STModel U b :=
        (rS.mdifferentiableAt (by simp)).comp b jp.differentiableAt.mdifferentiableAt
      have same : (mfderiv CutModel STModel (U∘e) q : SpaceModel→L[ℝ]SpaceTimeModel)=Pq :=
        κg.mfderiv_eq
      have cp : (mfderiv CutModel STModel (U∘e) q : SpaceModel→L[ℝ] SpaceTimeModel) a=
          (mfderiv CutModel STModel U b : SpaceModel→L[ℝ] SpaceTimeModel) (Eq₀ a) :=
        mfderiv_comp_apply (I:=CutModel) (I':=CutModel) (I'':=STModel) q fD
          (fin.mdifferentiableAt (by simp)) a
      exact (congrArg (fun C : SpaceModel→L[ℝ]SpaceTimeModel=>C a) same).symm.trans
        (cp.trans (congrArg (fun C : SpaceModel→L[ℝ]SpaceTimeModel=>C (Eq₀ a)) Uj))
    have jnz (a : SpaceModel) (ha : a≠0) : Eq₀ a≠0 := by
      intro zero
      have g : e.symm∘e=ᶠ[𝓝 q](id : C30RBase H→C30RBase H) :=
        ((isOpen_extChartAt_source (I:=CutModel) q).eventually_mem sourceq).mono (fun y hy=>e.left_inv hy)
      have eq : (mfderiv CutModel CutModel (e.symm∘e) q : SpaceModel→L[ℝ]SpaceModel)=
          (mfderiv CutModel CutModel (id : C30RBase H→C30RBase H) q : SpaceModel→L[ℝ]SpaceModel) := g.mfderiv_eq
      have p₀ : (mfderiv CutModel CutModel (id : C30RBase H→C30RBase H) q : SpaceModel→L[ℝ]SpaceModel) a=a :=
        by simp only [mfderiv_id] <;> rfl
      have cp : (mfderiv CutModel CutModel (e.symm∘e) q : SpaceModel→L[ℝ]SpaceModel) a=
          (mfderiv CutModel CutModel e.symm b : SpaceModel→L[ℝ]SpaceModel) (Eq₀ a) :=
        mfderiv_comp_apply (I:=CutModel) (I':=CutModel) (I'':=CutModel) q
          (ini.mdifferentiableAt (by simp)) (fin.mdifferentiableAt (by simp)) a
      have get := p₀.symm.trans ((congrArg (fun F : SpaceModel→L[ℝ]SpaceModel=>F a) eq).symm.trans cp)
      let inv : SpaceModel →L[ℝ] SpaceModel := mfderiv CutModel CutModel e.symm b
      change a = inv (Eq₀ a) at get
      have invzero : inv (Eq₀ a) = 0 :=
        (congrArg (fun t : SpaceModel => inv t) zero).trans (map_zero inv)
      exact ha (get.trans invzero)
    have rows := c30rTod5_the_true_M177_metric_in_the_original_unnormalized_height_room_is_the_canonical_rank_metric_of_the_same_actual_zero_graph
      D Q a1 ea eb eψ u q z zi far uc
    let B₀ (p : M) : ChartBilinear := met p
    let Bq : ChartBilinear := B₀ (κ q)
    have read (a c : SpaceTimeModel) : chartB A z a c=Bq (J a) (J c) := by
      have h₀ : chartB A z a c=met x (J a) (J c) :=
        c30rNativeTensorFromActualChartRows met A r z (fun i k=>(rows i k).symm) a c
      have sameB : B₀ x=B₀ (κ q) := congrArg B₀ event
      exact h₀.trans (congrArg (fun G : ChartBilinear=>G (J a) (J c)) sameB)
    have frame := c30rTrueCanonicalHeightHasItsOwnOrdinaryShape D Q q 0 s w b
      (wS.of_le (by norm_num)) zi far P0
    have ort (a : SpaceModel) : chartB A z n (Dg a)=0 := by
      have exp : (∑i : Ix3,a i • endUnitAxis i)=a := by ext i; simp [endUnitAxis,smul_eq_mul,eq_comm]
      have ax (i : Ix3) : chartB A z n (Dg (endUnitAxis i))=0 := frame.2.1 i
      rw [←exp]
      simp only [map_sum,map_smul,smul_eq_mul]
      exact Finset.sum_eq_zero (fun i _=>by rw [ax i,mul_zero])
    have shapeH : actualGraphImmersionNativeH A j b=h := by
      ext i k
      exact frame.2.2.1 i k
    have hread (a : SpaceModel) :
        chartB A z (Dg a) (Dg a)=c30rGlobalBaseTensor Q 0 x (J (Dg a)) (J (Dg a)) := by
      calc
        _=endMatrixPair (actualGraphImmersionNativeH A j b) a a :=
          (endMatrixPair_pullback (chartB A z) Dg a a).symm
        _=endMatrixPair h a a := by rw [shapeH]
        _=_ := by
          change endMatrixPair (c30rTrueInducedHorizontalGram D Q q 0 w b) a a=_
          unfold c30rTrueInducedHorizontalGram
          rw [Uj]
          exact endMatrixPair_pullback (c30rGlobalBaseTensor Q 0 x) (J.comp Dg) a a
    have pos (a : SpaceModel) (ha : a≠0) : 0<chartB A z (Dg a) (Dg a) := by
      have B := (c30rActualSharpGraphIsSpacelikeOnAllOriginalTangents D Q q 0 s w b wd zi far P0 a ha).1
      change 0<c30rGlobalSharpTensor Q 0 x ((mfderiv CutModel STModel U b) a) ((mfderiv CutModel STModel U b) a) at B
      rw [Uj,c30rGlobalSharpIsSameBaseConformal] at B
      change 0<L^(-(2/3):ℝ)*c30rGlobalBaseTensor Q 0 x (J (Dg a)) (J (Dg a)) at B
      rw [hread]
      exact pos_of_mul_pos_right B (Real.rpow_pos_of_pos L0 _).le
    have jt : J (eAxis 0)=H.T x := c30rSourceClockIsOriginal D q z zi
    have rowN : N q= -(chartB A z n (eAxis 0)) := by
      change -(Bq (J n) (D.a⁻¹ • H.T (κ q)))=_
      rw [a1,inv_one,one_smul,read,jt,event]
    have zeroS : Real.sqrt (1-(0:ℝ)^2)=1 := by norm_num
    have lapse := c30rMeasuredNativeRankLapse D Q q 0 s v f z zi far rfl P0
    change -(chartB A z n (Real.sqrt (1-(0:ℝ)^2) • eAxis 0))=c30rScaledPhysicalLapse 0 L P at lapse
    rw [zeroS,one_smul] at lapse
    have hU := c30rPressure_forces_metric_nonsingular G f z P0
    have hY := c30rPhysicalSharp_symmetric D Q q 0 z
    have equalLapse := c30rScaledPhysicalLapse_is_pairing G f z hY hU 0 L L0
    rw [zeroS,one_mul] at equalLapse
    have physical := rowN.trans (lapse.trans equalLapse)
    have B := (law q).2.2.2.2
    change 0<L^(-(2/3):ℝ)*(-chartB G z (stationaryGraphNormalCoord G f z) (eAxis 0)) ∧
      L^(-(2/3):ℝ)*(-chartB G z (stationaryGraphNormalCoord G f z) (eAxis 0))≤c30rLocalMassRead 0 L at B
    have ern : knActualRawPhysicalMarkedErnst H D x=actualPhysicalErnst H Q.a Q.b Q.ψ x := by
      apply Complex.ext <;> simp [knActualRawPhysicalMarkedErnst,actualPhysicalErnst,a1,ea,eb,eψ,pow_two,Complex.mul_re,Complex.mul_im]
    have de : Complex.normSq ((1-knActualRawPhysicalMarkedErnst H D x)/2)=d := by
      rw [ern]
      change Complex.normSq ((1-actualPhysicalErnst H Q.a Q.b Q.ψ (r z))/2)=
        Complex.normSq (denominator ((1-actualPhysicalErnst H Q.a Q.b Q.ψ (r z))/2) ((0:ℝ):ℂ))
      simp [denominator]
    have dp : 0<d := by
      have P := c30rPhysicalDenominator_interval_floor Q 0 le_rfl zero_le_one x
        (c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q x far)
      exact (sq_pos_of_pos P.1).trans_le P.2.2.1
    have Qp : 0<1+H.g x (H.T x) (H.T x) := by
      change -(H.g x (H.T x) (H.T x))<1 at far
      linarith only [far]
    have Formula : L=d/(1+H.g x (H.T x) (H.T x)) := by
      change d/(1-c30rSourceLambda 0*(-H.g x (H.T x) (H.T x)))=d/(1+H.g x (H.T x) (H.T x))
      norm_num [c30rSourceLambda,sub_neg_eq_add]
    have angle : chiAngle ((1-knActualRawPhysicalMarkedErnst H D x)/2) (Real.pi/2)=
        (1-knActualRawPhysicalMarkedErnst H D x)/2 := by
      simp [chiAngle,cosAngle,denominator,Real.cos_pi_div_two]
    have mass : m q=c30rLocalMassRead 0 L := by
      change (1+H.g (κ q) (D.a⁻¹ • H.T (κ q)) (D.a⁻¹ • H.T (κ q)))/
        (2*Complex.normSq (chiAngle ((1-knActualRawPhysicalMarkedErnst H D (κ q))/2) (Real.pi/2)))=_
      rw [←event,a1,inv_one,one_smul,angle,de,c30rLocalMassRead,Formula]
      field_simp [Qp.ne',dp.ne'] <;> ring
    change met (κ q) (J n) (J n)= -1 ∧ _ ∧ _ ∧ _
    refine ⟨(read n n).symm.trans frame.1.self_of_nhds,?_,?_,?_,?_,?_⟩
    · intro a
      change Bq (J n) (Pq a)=0
      exact (congrArg (fun t : SpaceTimeModel=>Bq (J n) t) (map a)).trans
        ((read n (Dg (Eq₀ a))).symm.trans (ort (Eq₀ a)))
    · intro a ha
      change 0<Bq (Pq a) (Pq a)
      exact lt_of_lt_of_eq (pos (Eq₀ a) (jnz a ha))
        ((read (Dg (Eq₀ a)) (Dg (Eq₀ a))).trans
          (congrArg (fun t : SpaceTimeModel=>Bq t t) (map a).symm))
    · exact physical.trans (congrArg (fun r : ℝ=>L^(-(2/3):ℝ)*r) (c30rSharpMeasuredLapse G f z hY hU))
    · rw [physical]
      exact B.1
    · rw [physical,mass]
      exact B.2
  exact ⟨D.productSmooth.comp (uc.prodMk contMDiff_id),fun q=>D.orbit (u q) q,
    fun q=>(same q).1,fun q=>(same q).2.1,fun q=>(same q).2.2.1,fun q=>(same q).2.2.2⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_original_rank_normal_is_the_actual_positive_contact_normal_and_pays_the_M177_spacelike_Gram
