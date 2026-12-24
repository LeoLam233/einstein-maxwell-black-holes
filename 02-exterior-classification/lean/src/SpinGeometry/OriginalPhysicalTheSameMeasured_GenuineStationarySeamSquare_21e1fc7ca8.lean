import C30RSeatSpin.C30RActualFiniteGaussAndDiracChainsReadTheSameCanonicalOriginalFaceGeometry
import C30RSeatSpin.OriginalPhysicalTheActualLocalSignedGraphKeepsOneSmallProductAndReadsTheSamePositiveEventFromItsWholeRegularInverse

/-! Keep the same final roof on its actual unscaled signed physical
chart. The whole regular collar now reads the positive events of
this local chart; it neither replaces the stationary vector nor
introduces a second metric, height, or signed radius. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Metric TopologicalSpace
open Tod4 SpinEnd SpinClifford Recovery StationaryRicci StationaryTransform RestHarmonic ChartCovariance
open EMClassification.C30RSeatEnds
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "R₀" => (ℝ×Ω)
local notation "Sg" => actualGraphFaceMetricSign
local notation "Rr" => actualFaceReflectLinear
variable {M S Y:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace Y]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

private theorem tod2ActualFixedFiniteFoot (q:Ω):
    let x:=c30rTod6ActualRegularAngularPoint (0,q)
    let z:=actualAxisRepack.symm (0,x)
    z 0=0 ∧ z 1=0 ∧ z=c30rTod5LiftArmScreen q ∧ Rr z=z:=by
  intro x z
  obtain ⟨top,foot⟩:=c30rLead14_actualAxisRepack_symm_reads_all_slots ((0:ℝ),x)
  have f(k:Ix3):z k.succ=x k:=foot k
  have g0:z 0=0:=top
  have g1:z 1=0:=by simpa [x,c30rTod6ActualRegularAngularPoint,endUnitAxis] using f 0
  have g2:z 2=q.1:=by simpa [x,c30rTod6ActualRegularAngularPoint,endUnitAxis] using f 1
  have g3:z 3=q.2:=by simpa [x,c30rTod6ActualRegularAngularPoint,endUnitAxis] using f 2
  refine ⟨g0,g1,?_,?_⟩
  · apply PiLp.ext
    intro j
    fin_cases j <;> simp [c30rTod5LiftArmScreen,eAxis,g0,g1,g2,g3]
  · apply PiLp.ext
    intro j
    fin_cases j <;> simp [actualFaceReflectLinear_slot,g0,g1,show Sg 2=(1:ℝ) by rfl,show Sg 3=(1:ℝ) by rfl]

private theorem tod2ActualOddFiniteHeightOnBothPhysicalHands
    (f:V→ℝ)(zero:∀x:V,x 0=0→actualGraphOddExtension f x=0):
    ∀x:V,actualGraphOddExtension f (actualGraphFaceReflect x)= -actualGraphOddExtension f x:=by
  intro x
  rcases lt_trichotomy (x 0) 0 with h|h|h
  · have hy:0≤actualGraphFaceReflect x 0:=by rw [actualGraphFaceReflect_normal];exact neg_nonneg.mpr h.le
    simp only [actualGraphOddExtension,if_pos hy,if_neg (not_le.mpr h),neg_neg]
  · have hx:actualGraphFaceReflect x 0=0:=by rw [actualGraphFaceReflect_normal,h,neg_zero]
    rw [zero x h,zero _ hx,neg_zero]
  · have hn:¬0≤actualGraphFaceReflect x 0:=by rw [actualGraphFaceReflect_normal];exact not_le.mpr (neg_lt_zero.mpr h)
    simp only [actualGraphOddExtension,if_neg hn,if_pos h.le]
    rw [actualGraphFaceReflect_involutive]

theorem c30rTod2_the_same_measured_finite_roof_keeps_its_actual_signed_ambient_readings_and_its_true_stationary_square_at_the_angular_mark
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(w:Q→ℝ)
    (e reg:OpenPartialHomeomorph Q (ℝ×Y))(k:OpenPartialHomeomorph Y Ω)(P:StationaryFlow Y)
    (κ μ ν sign B d c:ℝ)(cp:0<c)(sg:sign^2=1)
    (h₀ inverse:ℝ×Y→ℝ)(y:Y)(X:E→M)(g:ℝ→Cov2):
    let C:=c30rTod6PhysicalNullRelabel μ ν
    let F:=X ∘ C
    let Yp:=c30rTod6ActualRegularAngularPoint
    let G:=fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (g s))
    let K:=fun s=>actualCoordinatePull C (G s)
    let A:=K 0
    let B₁:=chartB (K 1)
    (∀p∈Ioo (0:ℝ) d×ˢ(univ:Set Y),∀t∈Icc (-B) B,
      t=sign*w (e.symm (-Real.log p.1,P.eval (-t) p.2))↔t=h₀ p) →
    (∀p∈Ioo (0:ℝ) c×ˢ(univ:Set Y),
      (inverse p,p.2)∈Ioo (0:ℝ) d×ˢ(univ:Set Y) ∧
      inverse p*Real.cosh (κ*h₀ (inverse p,p.2))=p.1 ∧
      reg.symm p=e.symm (-Real.log (inverse p),P.eval (-h₀ (inverse p,p.2)) p.2)) →
    C30RTod6TheTrueUnscaledSignedLimitHasAnEntireRegularInvertibleMeridianProduct Qe N e k P X g κ μ ν sign (k y) w B →
    ∀(O:Opens E)(W:E→E),c30rTod5LiftArmScreen (k y)∈O → ContDiffOn ℝ ∞ W O →
      (∀z∈O,Rr (W z)=W (Rr z)) →
      (∀z∈O,0<z 0→0<z 1→ContMDiffAt STModel STModel ∞ X z ∧
        mfderiv STModel STModel X z (W z)=H.T (X z)) →
    ∃(h:V→ℝ)(L:E≃L[ℝ]E)(U:Set E)(U₀:Set V)(a:ℝ)(S₀:Opens Ω),
      let T:=fun z:E=>L.symm (W (L z))
      let J:=actualStationaryGraphWrittenInclusion h
      let Z:=C ∘ J
      (∀z,L z=C z) ∧ IsOpen U ∧ U⊆C ⁻¹' (O:Set E) ∧ MapsTo Rr U U ∧
      ContDiffOn ℝ ∞ B₁ U ∧ ContDiffOn ℝ ∞ T U ∧ (∀i j,ContDiffOn ℝ ∞ (fun z=>A z i j) U) ∧
      (∀z∈U,T (Rr z)=Rr (T z)) ∧
      (∀z u v,B₁ (Rr z) (Rr u) (Rr v)=B₁ z u v) ∧ actualGraphFaceMetricPull A=A ∧
      (∀z∈U,B₁ z (eAxis 0) (eAxis 0)<0 ∧ chartB A z (eAxis 0) (eAxis 0)<0 ∧
        (1/2:ℝ)<1+B₁ z (T z) (T z)) ∧
      (∀z∈U,(A z).transpose=A z ∧ IsUnit (A z).det ∧
        ∃D:E≃L[ℝ]E,∀u v,chartB A z u v=graphMinkowskiPair (D u) (D v)) ∧
      (0≤B₁ (J (Yp (0,k y))) (T (J (Yp (0,k y)))) (T (J (Yp (0,k y))))) ∧
      (∀z∈U,0<C z 0→0<C z 1→ContMDiffAt STModel STModel ∞ F z ∧
        mfderiv STModel STModel F z (T z)=H.T (F z) ∧
        ∀u v,B₁ z u v=H.g (F z) (mfderiv STModel STModel F z u) (mfderiv STModel STModel F z v) ∧
          chartB A z u v=c30rGlobalSharpTensor Qe 0 (F z)
            (mfderiv STModel STModel F z u) (mfderiv STModel STModel F z v)) ∧
      IsOpen U₀ ∧ Yp (0,k y)∈U₀ ∧ ContDiffOn ℝ ∞ h U₀ ∧ MapsTo J U₀ U ∧
      (∀x:V,h (actualGraphFaceReflect x)= -h x) ∧
      (∀x∈U₀,0<actualGraphNativeFullJetPressure A (actualGraphFullJetDisplay h x)) ∧
      0<a ∧ a≤c ∧ k y∈S₀ ∧ (S₀:Set Ω)⊆k.target ∧ Convex ℝ (S₀:Set Ω) ∧
      ∀p∈Ioo (-a) a×ˢ(S₀:Set Ω),Yp p∈U₀ ∧
        (0<p.1→let q:=reg.symm (p.1,k.symm p.2)
          let z:=J (Yp p)
          F z=(N.product (w q,q)).val ∧
          0<Z (Yp p) 0 ∧ 0<Z (Yp p) 1 ∧ ContMDiffAt STModel STModel ∞ F z ∧
          mfderiv STModel STModel F z (T z)=H.T (F z) ∧
          ∀u v,B₁ z u v=H.g (F z) (mfderiv STModel STModel F z u) (mfderiv STModel STModel F z v) ∧
            chartB A z u v=c30rGlobalSharpTensor Qe 0 (F z)
              (mfderiv STModel STModel F z u) (mfderiv STModel STModel F z v)):=by
  intro C F Yp G K A B₁ root reverse geom O W pO ws even physical
  obtain ⟨raw,Z₀,Lip,small,r,b,rad,v,ρ,oldH,half,ys,rp,bp,radp,data,ag,au,az,_s₀,sm,_pde,trace,press,_ρs,_os,_locInv,_eq,own,full⟩:=geom
  let h:=actualGraphOddExtension half.b
  let p:=actualAxisRepack.symm ((0:ℝ),Yp (0,k y))
  obtain ⟨pn₀,pn₁,pEq,pR⟩:=tod2ActualFixedFiniteFoot (k y)
  have pZ:p∈Z₀:=by
    have hp:=Lip.here
    rw [au,az] at hp
    exact hp.2
  have cP:C p∈O:=by
    change c30rTod6PhysicalNullRelabel μ ν p∈O
    have foot:p=c30rTod5LiftArmScreen (k y):=pEq
    have here:p∈O:=foot.symm ▸ pO
    exact (c30rTod6_true_positive_units_fix_angular_zero μ ν p pn₀ pn₁).symm ▸ here
  obtain ⟨L,U,Lread,Uo,pU,_wu,uO,maps,Bs,Ts,As,Te,Be,Ae,time,lor,read⟩:=
    c30rTod2_the_same_measured_signed_chamber_and_its_actual_raw_stationary_vector_supply_one_symmetric_Gauss_room_with_the_original_two_metric_reads
      Qe X G μ ν raw Z₀ data O O.isOpen W ws even p pZ pR cP physical
  let J:=actualStationaryGraphWrittenInclusion h
  let U₁:=ball (Yp (0,k y)) (min rad (Lip.d/2))
  have rpos:0<min rad (Lip.d/2):=lt_min radp (half_pos Lip.radpos)
  have py:Yp (0,k y)∈U₁:=mem_ball_self rpos
  have hS:ContDiffOn ℝ ∞ h U₁:=sm.mono (ball_subset_ball (min_le_left _ _))
  have js:ContinuousOn J U₁:=by
    change ContinuousOn (fun x:V=>actualAxisRepack.symm (h x,x)) U₁
    exact actualAxisRepack.symm.continuous.comp_continuousOn (hS.continuousOn.prodMk continuousOn_id)
  have Jp:J (Yp (0,k y))=p:=by
    change actualAxisRepack.symm (h (Yp (0,k y)),Yp (0,k y))=p
    have h0:h (Yp (0,k y))=0:=trace _ pn₁
    rw [h0]
  let T:=fun z:E=>L.symm (W (L z))
  have g1:∃D:E≃L[ℝ]E,∀u v,B₁ p u v=graphMinkowskiPair (D u) (D v):=by
    have pay:=(data.2.2 1 ⟨zero_le_one,le_rfl⟩).2 p pZ
    obtain ⟨D,dRead⟩:=pay.2.2.2.2.1
    refine ⟨D,fun u v=>?_⟩
    have sym:(K 1 p).transpose=K 1 p:=pay.2.2.2.1
    have pair:chartB (K 1) p u v=actualFillingPair4 (K 1 p) u v:=by
      rw [chartB_eval,actualFillingPair4]
      simp only [Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      have swap:K 1 p j i=K 1 p i j:=congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j) sym
      rw [swap];ring
    exact pair.trans (dRead u v)
  have oddAxis:Rr (eAxis 0)= -eAxis 0:=by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [actualFaceReflectLinear_slot,eAxis,
      show Sg 0=(-1:ℝ) by rfl,show Sg 1=(-1:ℝ) by rfl,
      show Sg 2=(1:ℝ) by rfl,show Sg 3=(1:ℝ) by rfl]
  have foot:0≤B₁ (J (Yp (0,k y))) (T (J (Yp (0,k y)))) (T (J (Yp (0,k y)))):=by
    rw [Jp]
    exact (the_original_signed_finite_metric_and_its_odd_timelike_and_even_stationary_vectors_produce_the_positive_rank_denominator_in_the_same_symmetric_open_room
      U Uo p pU pR B₁ T (eAxis 0) Bs.continuousOn Ts.continuousOn oddAxis (Te p pU) (Be p) (time p pU).1 g1).1
  let U₀:Set V:=U₁∩J ⁻¹' U
  have U₀o:IsOpen U₀:=js.isOpen_inter_preimage isOpen_ball Uo
  have U₀c:Yp (0,k y)∈U₀:=⟨py,by change J (Yp (0,k y))∈U; rwa [Jp]⟩
  have Hp(x:V)(hx:x∈U₀):0<actualGraphNativeFullJetPressure A (actualGraphFullJetDisplay h x):=
    Lip.pressure.trans_le (press x (ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hx.1)))
  obtain ⟨OpenFoot,δ,yopen,Ssub,δp,δr,all⟩:=full
  have atSmall(p:R₀)(hp:p∈Ioo (0:ℝ) δ×ˢ(OpenFoot:Set Ω)):p∈Ioo (0:ℝ) r×ˢ(small:Set Ω):=
    ⟨⟨hp.1.1,hp.1.2.trans_le δr⟩,Ssub hp.2⟩
  obtain ⟨a,ap,ac,S₀,yS,_sK,sT,cv,flight⟩:=
    c30rTod2_the_same_actual_small_signed_product_reads_the_exact_original_positive_events_from_its_whole_regular_collar
      N w e reg k P κ μ ν sign B d c δ cp δp sg h₀ inverse v h X raw U₀ U₀o OpenFoot y yopen U₀c
      root reverse (fun p hp=>
        let locOwn:=own p (atSmall p hp)
        let whole:=all p hp
        ⟨locOwn.2.2.1,whole.1,locOwn.2.2.2.1,whole.2.2.1,locOwn.2.2.2.2.1,locOwn.2.2.2.2.2.1⟩)
  refine ⟨h,L,U,U₀,a,S₀,Lread,Uo,uO,maps,Bs,Ts,As,Te,Be,Ae,time,lor,foot,read,U₀o,U₀c,hS.mono inter_subset_left,
    inter_subset_right,tod2ActualOddFiniteHeightOnBothPhysicalHands half.b trace,Hp,ap,ac,yS,sT,cv,?_⟩
  intro u hu
  obtain ⟨hU,f⟩:=flight u hu
  refine ⟨hU,?_⟩
  intro yes
  obtain ⟨hR,event⟩:=f yes
  have yep:J (Yp u)∈U:=hU.2
  have e₀:0<C (J (Yp u)) 0:=hR.2.1
  have e₁:0<C (J (Yp u)) 1:=hR.2.2
  obtain ⟨fs,t,m⟩:=read (J (Yp u)) yep e₀ e₁
  exact ⟨event,e₀,e₁,fs,t,m⟩

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_same_measured_finite_roof_keeps_its_actual_signed_ambient_readings_and_its_true_stationary_square_at_the_angular_mark