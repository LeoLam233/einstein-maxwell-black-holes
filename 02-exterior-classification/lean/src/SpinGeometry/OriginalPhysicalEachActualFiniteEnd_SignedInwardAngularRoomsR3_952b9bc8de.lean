import C30RSeatSpin.OriginalPhysicalTheSamePrescribedSignedFiniteGraphPaysItsOwnWholeInwardPhysicalFormRoomR6
import C30RSeatSpin.OriginalPhysicalTheSameFinalCofinalSequenceGivesAllActualPositiveFiniteEndCollarsAndTheirOwnRawPhysicalSignedRoomsR2
import C30RSeatSpin.OriginalPhysicalEveryActualCompactFiniteAngularBodyKeepsItsNativeSmallRoomCoverAndLiteralUnscaledProductCoordinatesR2

/-! Retain the physical room and its exact unscaled coordinate radius at
each original angle. Compactness picks one common attachment radius
only after all these rooms and their actual writers have been selected. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Metric Matrix TopologicalSpace
open Tod4 SpinEnd SpinEnd.C30RSeatSpin SpinClifford Recovery StationaryRicci StationaryTransform RestHarmonic ChartCovariance
open EMClassification.C30RSeatEnds EMClassification.Tod3.SpinObstruction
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
local notation "PC" => 𝓘(ℝ,Ω)

def C30RTod2TrueInwardRowsOfOneChosenFiniteAngularWriterAndItsActualSymmetricAmbient
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(θ:ℝ)(w:Q→ℝ)
    (reg:OpenPartialHomeomorph Q (ℝ×Y))(k:OpenPartialHomeomorph Y Ω)(y:Y)
    (F:E→M)(Pside:Set E)(A:Cov2)(G:E→ChartBilinear)(h:V→ℝ)(T:E→E)
    (E₀:Set E)(W:Set V)(a:ℝ)(S₀:Opens Ω)(a₀ b₀ ψ:E→ℝ)(B₀:Ix4→E→ChartBilinear):Prop:=
    let α:=N.a⁻¹
    let Yp:=c30rTod6ActualRegularAngularPoint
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
    ∀p∈Ioo (-a) a×ˢ(S₀:Set Ω),Yp p∈W ∧
      (0<p.1→let q:=reg.symm (p.1,k.symm p.2)
        let z:=J (Yp p)
        F z=(N.product (w q,q)).val ∧ z∈Pside ∧ ContMDiffAt STModel STModel ∞ F z ∧
        mfderiv STModel STModel F z (T z)=H.T (F z) ∧
        ∀u v,G z u v=H.g (F z) (mfderiv STModel STModel F z u) (mfderiv STModel STModel F z v) ∧
          chartB A z u v=c30rGlobalSharpTensor Qe 0 (F z)
            (mfderiv STModel STModel F z u) (mfderiv STModel STModel F z v))

structure C30RTod2OneActualFiniteAngularInwardChamberWithItsSymmetricAmbient
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(θ:ℝ)(w:Q→ℝ)
    (ch:ChartedSpace Ω Y)(reg:OpenPartialHomeomorph Q (ℝ×Y))(c:ℝ)(y:Y) where
  k : OpenPartialHomeomorph Y Ω
  base : y∈k.source
  forward : letI:=ch; ContMDiffOn PC PC ∞ k k.source
  backward : letI:=ch; ContMDiffOn PC PC ∞ k.symm k.target
  writer : E→M
  positiveWedge : Set E
  parameterZero : Cov2
  rawGram : E→ChartBilinear
  rawSymm : ∀z u v,rawGram z u v=rawGram z v u
  roof : V→ℝ
  time : E→E
  ambient : Set E
  spatial : Set V
  radius : ℝ
  angle : Opens Ω
  electric : E→ℝ
  magnetic : E→ℝ
  twist : E→ℝ
  rawForms : Ix4→E→ChartBilinear
  positiveRadius : 0<radius
  belowCollarRadius : radius≤c
  center : k y∈angle
  target : (angle:Set Ω)⊆k.target
  convex : Convex ℝ (angle:Set Ω)
  actual : C30RTod2TrueInwardRowsOfOneChosenFiniteAngularWriterAndItsActualSymmetricAmbient N Qe θ w reg k y writer
    positiveWedge parameterZero rawGram roof time ambient spatial radius angle electric magnetic twist rawForms

def C30RTod2TheActualFiniteAngularBookBeforeItsCommonAttachmentWithItsSymmetricAmbient
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(θ:ℝ)(w:Q→ℝ)
    (ch:ChartedSpace Ω Y)(e:OpenPartialHomeomorph Q (ℝ×Y)):Prop:=
  ∃ (c:ℝ)(reg:OpenPartialHomeomorph Q (ℝ×Y))(T W:ActualTopologicalProductCollar Q Y),
    0<c ∧ (∀q:Q,q∈reg.source→q∈e.source) ∧
    (∀q:Q,q∈T.U↔q∈e.source∧T.lower<(e q).1) ∧
    (W.U:Set Q)⊆reg.source ∧ (W.U:Set Q)⊆T.U ∧
    (∀q:W.U,(W.coordinates q).1=(reg q.val).2 ∧
      Real.exp (-(W.coordinates q).2.val)=(reg q.val).1) ∧
    (∀t:ℝ,W.lower<t→∃s:ℝ,T.lower<s∧
      (actualSpinTrueOpenTailAbovePhysicalHeight T s:Set Q)⊆actualSpinTrueOpenTailAbovePhysicalHeight W t) ∧
    ∃ R:∀y:Y,C30RTod2OneActualFiniteAngularInwardChamberWithItsSymmetricAmbient N Qe θ w ch reg c y,
      ∃ (J:Finset Y)(a:ℝ),0<a ∧ 2*a<Real.exp (-W.lower) ∧
        (∀y∈J,a<(R y).radius) ∧
        ∀y:Y,∃j∈J,y∈(R j).k.source ∩ (R j).k ⁻¹' ((R j).angle:Set Ω)

set_option maxRecDepth 10000 in
theorem c30rTod2_each_actual_positive_collar_has_its_original_finite_inward_cover_and_the_same_symmetric_ambient_metric
    [CompactSpace Y][Nonempty Y]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(θ:ℝ)
    (w:Q→ℝ)(ch:ChartedSpace Ω Y)
    (e e₀:OpenPartialHomeomorph Q (ℝ×Y))(p act:StationaryFlow Y)(speed κ l:ℝ)
    (positive:C30RTod2PositiveUncutSectionHasItsWholeOriginalRegularCollarAndItsSameLocalActualPhysicalWriters H N Qe ch e e₀ p act speed κ l w):
    C30RTod2TheActualFiniteAngularBookBeforeItsCommonAttachmentWithItsSymmetricAmbient N Qe θ w ch e:=by
  classical
  letI : ChartedSpace Ω Y := ch
  obtain ⟨_,B,_,sign,_,collar,localRoom⟩:=positive
  obtain ⟨d,_,hr,_,root,b,c,reg,inverse,T,W,cp,_,_,source,_,reverse,log,Treg,WT,regRead,cofinal⟩:=collar
  have chambers(y:Y):Nonempty (C30RTod2OneActualFiniteAngularInwardChamberWithItsSymmetricAmbient N Qe θ w ch reg c y):=by
    obtain ⟨k,X,g,_,_,μ,ν,base,kb,kf,_,_,_,_,_,signed,raw⟩:=localRoom y
    let C:=c30rTod6PhysicalNullRelabel μ ν
    let F:=X∘C
    let K:=fun s=>actualCoordinatePull C (originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (g s)))
    let A:=K 0
    let G:=chartB (K 1)
    let Pside:={z:E|0<C z 0 ∧ 0<C z 1}
    obtain ⟨h,time,E₀,S₁,a,S₀,ae,be,te,forms,paid⟩:=
      c30rTod2_the_same_prescribed_finite_sector_gives_its_unchanged_signed_Gauss_graph_and_all_its_original_inward_forms_on_one_smaller_actual_product
        N Qe θ w e reg k p κ μ ν speed B d c cp sign hr inverse y X g (fun a ha=>(root a ha).2) reverse signed raw
    obtain ⟨Eo,turn,gs,ts,As,tt,gg,aa,clock,lor,mix,Wo,here,hs,into,odd,press,
      es,ms,ps,fs,safe,ωs,βs,ss,alt,physical,rows,ap,ac,ys,sub,cv,flight⟩:=paid
    have symm(z u v:E):G z u v=G z v u:=by
      let S:=actualFaceNullBlendedMetric (g 1)
      let Bm:=originalFiniteFaceSymmetricRecord S
      have sms(a:E):(Bm a).transpose=Bm a:=by
        ext i j
        change (S a j i+S a i j)/2=(S a i j+S a j i)/2
        rw [add_comm (S a j i) (S a i j)]
      have same:(K 1 z).transpose=K 1 z:=actual_coordinatePull_symmetric Bm C sms z
      change chartB (K 1) z u v=chartB (K 1) z v u
      rw [chartB_eval,chartB_eval]
      simp only [Finset.sum_mul,Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have swap:K 1 z j i=K 1 z i j:=congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M i j) same
      rw [swap]
      ring
    exact ⟨⟨k,base,kf,kb,F,Pside,A,G,symm,h,time,E₀,S₁,a,S₀,ae,be,te,forms,ap,ac,ys,sub,cv,
      ⟨Eo,turn,gs,ts,As,tt,gg,aa,clock,lor,mix,Wo,here,hs,into,odd,press,
        es,ms,ps,fs,safe,ωs,βs,ss,alt,physical,rows,flight⟩⟩⟩
  let R:=fun y=>Classical.choice (chambers y)
  obtain ⟨_,J,a,ap,small,cut,cover,_⟩:=
    c30rTod2_the_same_compact_marked_angles_have_one_finite_original_chart_cover_and_one_common_smaller_positive_unscaled_radius
      (fun y=>(R y).k) (fun y=>(R y).angle) (fun y=>(R y).radius)
      (fun y=>(R y).base) (fun y=>(R y).center) (fun y=>(R y).target) (fun y=>(R y).positiveRadius)
      (Real.exp (-W.lower)/2) (half_pos (Real.exp_pos _))
  have smaller:2*a<Real.exp (-W.lower):=by linarith only [small]
  exact ⟨c,reg,T,W,cp,(fun q hq=>((source q).mp hq).1),log,Treg,WT,regRead,cofinal,R,J,a,ap,smaller,cut,cover⟩

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_each_actual_positive_collar_has_its_original_finite_inward_cover_and_the_same_symmetric_ambient_metric
