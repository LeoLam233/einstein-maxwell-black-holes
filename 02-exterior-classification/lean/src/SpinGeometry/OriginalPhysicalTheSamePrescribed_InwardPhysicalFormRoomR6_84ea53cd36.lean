import C30RSeatSpin.OriginalPhysicalTheSameMeasuredFiniteRoofKeepsItsExactAmbientReadsAndGenuineStationarySeamSquare
import C30RSeatSpin.OriginalPhysicalTheSameFourOriginalSignedFormsPassThroughTheActualRegularNullUnitsWithAllTheirTruePhysicalRowsR3
import C30RSeatSpin.OriginalPhysicalTheOneTrueSignedFiniteGraphReadsItsActualSmoothDiracRowsAndTheirOriginalPositiveSideTogetherR2
import C30RSeatSpin.OriginalPhysicalEveryActualCompactFiniteAngularBodyKeepsItsNativeSmallRoomCoverAndLiteralUnscaledProductCoordinatesR2

/-! The chosen true signed physical strip pays the inward forms of its
own uncut graph. The positive metric, spacetime event, parameter-zero
graph, four raw forms and the angular focus are all kept. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Metric Matrix TopologicalSpace
open Tod4 SpinEnd SpinEnd.C30RSeatSpin SpinClifford Recovery StationaryRicci StationaryTransform RestHarmonic ChartCovariance
open EMClassification.C30RSeatEnds
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "R₀" => (ℝ×Ω)
local notation "Rr" => actualFaceReflectLinear
variable {M S Y:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace Y]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

private def tod2ThePhysicalFourFieldBilinearPull (C:E→L[ℝ]E):ChartBilinear→L[ℝ]ChartBilinear:=
  ((ContinuousLinearMap.compL ℝ E (E→L[ℝ]ℝ) (E→L[ℝ]ℝ))
      ((ContinuousLinearMap.compL ℝ E E ℝ).flip C)).comp
    ((ContinuousLinearMap.compL ℝ E E (E→L[ℝ]ℝ)).flip C)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem c30rTod2_the_same_prescribed_finite_sector_gives_its_unchanged_signed_Gauss_graph_and_all_its_original_inward_forms_on_one_smaller_actual_product
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(θ:ℝ)(w:Q→ℝ)
    (e reg:OpenPartialHomeomorph Q (ℝ×Y))(k:OpenPartialHomeomorph Y Ω)(P:StationaryFlow Y)
    (κ μ ν sign B d c:ℝ)(cp:0<c)(sg:sign^2=1)
    (h₀ inverse:ℝ×Y→ℝ)(y:Y)(X:E→M)(g:ℝ→Cov2)
    (root:∀p∈Ioo (0:ℝ) d×ˢ(univ:Set Y),∀t∈Icc (-B) B,
      t=sign*w (e.symm (-Real.log p.1,P.eval (-t) p.2))↔t=h₀ p)
    (reverse:∀p∈Ioo (0:ℝ) c×ˢ(univ:Set Y),
      (inverse p,p.2)∈Ioo (0:ℝ) d×ˢ(univ:Set Y) ∧
      inverse p*Real.cosh (κ*h₀ (inverse p,p.2))=p.1 ∧
      reg.symm p=e.symm (-Real.log (inverse p),P.eval (-h₀ (inverse p,p.2)) p.2))
    (geom:C30RTod6TheTrueUnscaledSignedLimitHasAnEntireRegularInvertibleMeridianProduct Qe N e k P X g κ μ ν sign (k y) w B)
    (raw:C30RTod2PrescribedFiniteWriterHasItsOwnActualRawPhysicalFields H X (c30rTod5LiftArmScreen (k y))):
    let C:=c30rTod6PhysicalNullRelabel μ ν
    let F:=X∘C
    let K:=fun s=>actualCoordinatePull C (originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (g s)))
    let A:=K 0
    let G:=chartB (K 1)
    let Yp:=c30rTod6ActualRegularAngularPoint
    let Pside:={z:E|0<C z 0 ∧ 0<C z 1}
    let α:=N.a⁻¹
    ∃(h:V→ℝ)(T:E→E)(E₀:Set E)(W:Set V)(a:ℝ)(S₀:Opens Ω)
      (a₀ b₀ ψ:E→ℝ)(B₀:Ix4→E→ChartBilinear),
      let J:=actualStationaryGraphWrittenInclusion h
      let T₀:=fun x=>α • T (J x)
      let v:=fderiv ℝ J
      let f:=fun x=> -(α^2*G (J x) (T (J x)) (T (J x)))
      let U:=fun x=>knActualSmoothFiniteFaceUntransformedU α (f x) (a₀ (J x)) (b₀ (J x)) (ψ (J x))
      let Φ:=fun x=>Complex.mk (Real.cos θ) (Real.sin θ)*knActualSmoothFiniteFaceCharge α (a₀ (J x)) (b₀ (J x))
      let q:=fun x=>1+G (J x) (T₀ x) (T₀ x)
      let L:=fun x i=>knActualPhysicalClockFreeHorizontalFaceRank (G (J x)) (T₀ x) (v x (endUnitAxis i))
      let D:=fun x i=>actualFiniteSignedPhaseAndADMCorrectedInputs (fun k=>B₀ k (J x)) α θ (a₀ (J x)) (b₀ (J x)) i
      let omegaRows:=fun x i j=>∑ m:Ix4,actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients (U x) (Φ x) (q x) m*
        D x m (L x i) (L x j)
      let β:=fun x i j=>trueFinitePairedElectricFormValue (U x) (Φ x) (q x) (D x) (L x i) (L x j)
      let s:=fun x i=>G (J x) (T₀ x) (v x (endUnitAxis i))/q x
      IsOpen E₀ ∧ MapsTo Rr E₀ E₀ ∧ ContDiffOn ℝ ∞ G E₀ ∧ ContDiffOn ℝ ∞ T E₀ ∧
      (∀i j,ContDiffOn ℝ ∞ (fun z=>A z i j) E₀) ∧ (∀z∈E₀,T (Rr z)=Rr (T z)) ∧
      (∀z u v,G (Rr z) (Rr u) (Rr v)=G z u v) ∧ actualGraphFaceMetricPull A=A ∧
      (∀z∈E₀,G z (eAxis 0) (eAxis 0)<0 ∧ chartB A z (eAxis 0) (eAxis 0)<0 ∧ (1/2:ℝ)<1+G z (T z) (T z)) ∧
      (∀z∈E₀,(A z).transpose=A z ∧ IsUnit (A z).det ∧
        ∃D:E≃L[ℝ]E,∀u v,chartB A z u v=graphMinkowskiPair (D u) (D v)) ∧
      (∀z∈E₀,z 0=0→z 1=0→∀n v:E,n 2=0→n 3=0→v 0=0→v 1=0→∀i:Ix4,B₀ i z n v=0) ∧
      IsOpen W ∧ Yp (0,k y)∈W ∧ ContDiffOn ℝ ∞ h W ∧ MapsTo J W E₀ ∧
      (∀x:V,h (actualGraphFaceReflect x)= -h x) ∧
      (∀x∈W,0<actualGraphNativeFullJetPressure A (actualGraphFullJetDisplay h x)) ∧
      ContDiffOn ℝ ∞ a₀ E₀ ∧ ContDiffOn ℝ ∞ b₀ E₀ ∧ ContDiffOn ℝ ∞ ψ E₀ ∧
      (∀i,ContDiffOn ℝ ∞ (B₀ i) E₀) ∧
      (∀x∈W,(1/2:ℝ)<q x ∧ (1/4:ℝ)<(U x).re ∧ U x≠0) ∧
      (∀i j,ContDiffOn ℝ ∞ (fun x=>omegaRows x i j) W) ∧ (∀i j,ContDiffOn ℝ ∞ (fun x=>β x i j) W) ∧
      (∀i,ContDiffOn ℝ ∞ (fun x=>s x i) W) ∧ (∀x∈W,∀i j,β x i j= -β x j i) ∧
      (∀x∈W∩J⁻¹' Pside,U x=(1-knActualRawPhysicalMarkedErnst H N (F (J x)))/2 ∧
        Φ x=Complex.mk (Real.cos θ) (Real.sin θ)*knActualOriginalCoulombPotentialAt H N (F (J x)) ∧
        ∀i u v,D x i u v=actualSameFinalOriginalFourPhysicalFormSlots H N θ (F (J x)) i
          (mfderiv STModel STModel F (J x) u) (mfderiv STModel STModel F (J x) v)) ∧
      (∀x∈W,∀i j,(∀m,B₀ m (J x) (L x i) (L x j)=0) → omegaRows x i j=0 ∧ β x i j=0) ∧
      0<a ∧ a≤c ∧ k y∈S₀ ∧ (S₀:Set Ω)⊆k.target ∧ Convex ℝ (S₀:Set Ω) ∧
      ∀p∈Ioo (-a) a×ˢ(S₀:Set Ω),Yp p∈W ∧
        (0<p.1→let q:=reg.symm (p.1,k.symm p.2)
          let z:=J (Yp p)
          F z=(N.product (w q,q)).val ∧ z∈Pside ∧ ContMDiffAt STModel STModel ∞ F z ∧
          mfderiv STModel STModel F z (T z)=H.T (F z) ∧
          ∀u v,G z u v=H.g (F z) (mfderiv STModel STModel F z u) (mfderiv STModel STModel F z v) ∧
            chartB A z u v=c30rGlobalSharpTensor Qe 0 (F z)
              (mfderiv STModel STModel F z u) (mfderiv STModel STModel F z v)):=by
  intro C F K A G Yp Pside α
  let p:=c30rTod5LiftArmScreen (k y)
  have pn₀:p 0=0:=by simp [p,c30rTod5LiftArmScreen,eAxis]
  have pn₁:p 1=0:=by simp [p,c30rTod5LiftArmScreen,eAxis]
  obtain ⟨O,_,v,a,b,ψ,Braw,pO,vs,vp,as,bs,ps,Bs,alt,original,mixed⟩:=
    c30rTod2_the_verbatim_original_signed_writer_pays_all_alternating_Maxwell_and_Komar_fields_including_the_actual_finite_zero_face
      H N X p pn₀ pn₁ raw
  have rawFields:=c30rTod2_the_original_four_alternating_forms_and_Ernst_primitives_read_their_same_regular_physical_writer_after_its_two_literal_null_units
    H N X μ ν O a b ψ Braw as bs ps Bs alt mixed
    (fun z hz z₀ z₁=>let pay:=original z hz z₀ z₁;⟨pay.1,pay.2.1,pay.2.2.2.2⟩)
  obtain ⟨_,ar,br,pr,sr,altern,phys,seam⟩:=rawFields
  obtain ⟨h,L,E₀,U₀,a₁,S₁,_,Eo,sub,maps,Gs,Ts,As,Tturn,Gturn,Aturn,time,lor,foot,ambient,
    Uo,here,hs,into,odd,press,aP,ac,yS,St,cv,flight⟩:=
    c30rTod2_the_same_measured_finite_roof_keeps_its_actual_signed_ambient_readings_and_its_true_stationary_square_at_the_angular_mark
      N Qe w e reg k P κ μ ν sign B d c cp sg h₀ inverse y X g root reverse geom O v pO vs vp
      (fun z hz z₀ z₁=>let pay:=original z hz z₀ z₁;⟨pay.1,pay.2.2.1⟩)
  let T:=fun z:E=>L.symm (v (L z))
  let J:=actualStationaryGraphWrittenInclusion h
  have jo:ContDiffOn ℝ ∞ J U₀:=
    actualAxisRepack.symm.contDiff.comp_contDiffOn (hs.prodMk contDiff_id.contDiffOn)
  have trich(z:E)(hz:z∈E₀∩Pside):=phys z (sub hz.1) hz.2.1 hz.2.2
  obtain ⟨W,Wo,w₀,wsub,safe,ωs,βs,ss,βa,real,zero⟩:=
    the_actual_signed_finite_end_graph_owns_its_smooth_inward_Dirac_rows_and_their_same_original_physical_four_inputs_and_has_no_new_mixed_seam_row
      H N θ E₀ Pside Eo U₀ Uo (Yp (0,k y)) here F J jo into G T (a∘C) (b∘C) (ψ∘C)
      (fun i z=>tod2ThePhysicalFourFieldBilinearPull C (chartB (Braw i) (C z)))
      Gs Ts (ar.mono sub) (br.mono sub) (pr.mono sub) (fun i=>(sr i).mono sub)
      (fun z _=>altern z) foot
      (fun z hz=>(trich z hz).2.1)
      (fun z hz=>by
        obtain ⟨_,tc,g⟩:=ambient z hz.1 hz.2.1 hz.2.2
        have tg:mfderiv STModel STModel F z (T z)=H.T (F z):=tc
        have gg:G z (T z) (T z)=H.g (F z) (mfderiv STModel STModel F z (T z)) (mfderiv STModel STModel F z (T z)):=
          (g (T z) (T z)).1
        rw [tg] at gg
        exact gg)
      (fun z hz=>let r:=trich z hz;⟨r.2.2.1,r.2.2.2.1,r.2.2.2.2.1⟩)
      (fun z hz i u v=>by
        let K:=actualOriginalKillingTensor H
        let all:Ix4→MetricField M:=![H.F,actualOrientedDual N.orientation H.g H.F,K,actualOrientedDual N.orientation H.g K]
        let slice:Ix4→ChartBilinear:=![H.F (F z),actualOrientedDual N.orientation H.g H.F (F z),K (F z),
          actualOrientedDual N.orientation H.g K (F z)]
        have slot:all i (F z)=slice i:=by fin_cases i <;> rfl
        have e:=congrArg (fun B:ChartBilinear=>B (mfderiv STModel STModel F z u) (mfderiv STModel STModel F z v)) slot
        change _=slice i (mfderiv STModel STModel F z u) (mfderiv STModel STModel F z v)
        exact ((trich z hz).2.2.2.2.2 i u v).trans e)
  let ax:=originalCylinderAxisCL
  have axp:∀p:R₀,ax.symm p=Yp p:=
    c30rTod2_the_unscaled_regular_product_slots_and_reflection_are_exactly_the_real_original_signed_spatial_coordinates.1
  let D:Set R₀:=ax.symm⁻¹' W∩Prod.snd⁻¹' (S₁:Set Ω)
  have Do:IsOpen D:=(Wo.preimage ax.symm.continuous).inter (S₁.isOpen.preimage continuous_snd)
  have inD:(0,k y)∈D:=by
    refine ⟨?_,yS⟩
    change ax.symm (0,k y)∈W
    rw [axp]
    exact w₀
  obtain ⟨r,rr,ballD⟩:=Metric.isOpen_iff.mp Do (0,k y) inD
  let S₀:Opens Ω:=⟨ball (k y) r,isOpen_ball⟩
  have box(t:ℝ)(z:Ω)(ht:|t|<r)(hz:z∈S₀):(t,z)∈D:=by
    apply ballD
    change max (dist t (0:ℝ)) (dist z (k y))<r
    exact max_lt (by simpa only [Real.dist_eq,sub_zero] using ht) hz
  have sT:(S₀:Set Ω)⊆(S₁:Set Ω):=fun z hz=>(box 0 z (by simpa only [abs_zero] using rr) hz).2
  let a₂:=min a₁ r
  refine ⟨h,T,E₀,W,a₂,S₀,a∘C,b∘C,ψ∘C,(fun i z=>tod2ThePhysicalFourFieldBilinearPull C (chartB (Braw i) (C z))),Eo,maps,Gs,Ts,As,Tturn,Gturn,Aturn,time,lor,
    (fun z hz=>seam z (sub hz)),Wo,w₀,hs.mono wsub,wsub.trans into,odd,(fun z hz=>press z (wsub hz)),
    ar.mono sub,br.mono sub,pr.mono sub,(fun i=>(sr i).mono sub),safe,ωs,βs,ss,βa,real,zero,
    lt_min aP rr,(min_le_left _ _).trans ac,mem_ball_self rr,sT.trans St,convex_ball _ _,?_⟩
  intro t ht
  have td:t∈D:=box t.1 t.2 ((abs_lt.mpr ht.1).trans_le (min_le_right _ _)) ht.2
  have tw:Yp t∈W:=by
    have v:ax.symm t∈W:=td.1
    rwa [axp t] at v
  have old:t∈Ioo (-a₁) a₁×ˢ(S₁:Set Ω):=
    ⟨⟨(neg_le_neg (min_le_left _ _)).trans_lt ht.1.1,ht.1.2.trans_le (min_le_left _ _)⟩,td.2⟩
  refine ⟨tw,?_⟩
  intro tp
  obtain ⟨eve,z₀,z₁,sm,dir,met⟩:=(flight t old).2 tp
  exact ⟨eve,⟨z₀,z₁⟩,sm,dir,met⟩

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_same_prescribed_finite_sector_gives_its_unchanged_signed_Gauss_graph_and_all_its_original_inward_forms_on_one_smaller_actual_product
