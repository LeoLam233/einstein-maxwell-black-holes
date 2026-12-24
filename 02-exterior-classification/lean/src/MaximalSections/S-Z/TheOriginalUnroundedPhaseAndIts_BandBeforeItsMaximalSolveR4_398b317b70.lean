import C30RTod5TheSameLongEndBandUsesTheExactUnroundedCorotationOfItsRetainedOriginalPageEvenWhenItsWrittenSignedCoordinateClipsR3
import C30RTod5EachActualClosedShoulderSelectsItsOwnReceivingAngularChartInsideOneCompleteSignedSharpBand
import C30RTod5EveryPointOfTheTrueLongBandKeepsTheExactOriginalHeadDepthAndTheCorrectUnroundedPhysicalPhaseOnItsRetainedSideR2

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Matrix ContinuousLinearMap
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

universe u v
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type v}[Fintype (Option I)]{Y:I→Type u}[∀i,TopologicalSpace (Y i)]
local notation "Q" => (C30RBase H)
local notation "Idx" => Option I
local notation "Ω" => (ℝ×ℝ)
local notation "Ang" => C30RTod5SharpRimAngle Y
local notation "Nov" => (C30RTod5SharpRimVectorModel (I:=I))
local notation "Aw" => (Σ i:Idx,Ang i)
local instance : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace

set_option maxHeartbeats 0 in
/-- An actual long end does not use its clipped coordinate to
compute the old extremal phase. At its closed shoulder it uses
the true physical receiving chart of that very point and parameter. -/
theorem c30rTod5_the_same_actual_long_bands_pay_all4_native_velocity_signs_from_the_real_unrounded_original_phase_and_their_own_genuine_receiving_shoulders
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(b c h:Idx→ℝ)
    (rh:∀i,B.base i<h i)(hc:∀i,h i<c i)
    (φ:Idx→ℝ→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)
    (price:∀i,StrictAnti (φ i) ∧ φ i (b i)=1 ∧ (p i).source=Ioi (b i))
    {K:Set Q}{d:K→ℝ}
    (A:ActualFillingOriginalInteriorAndTerminalCharts d Q Aw Ω)
    (R:C30RTod5ActualSameTruncationShellRoster A L Idx)
    (labels:R.label=Sigma.fst)(sides:∀i,R.side i=Subtype.val ⁻¹' (B.log i).source)
    (small:∀i,R.hi i<1)
    (src:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source)
    (rd:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=
      c30rTod5PhysicalRimChart B.log p B.angle j q.val)
    {S₀:Set ℝ}(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₀)
    (P:C30RTod5OriginalAngularCapSeed R S₀)
    (scaledInner:∀i,P.kind i=.degenerate→
      R.hi i=P.gapUnits i*(3*P.scale i/4) ∧ P.scale i=4*Real.exp (-(c i)) ∧
      ∀s,φ i s=P.gapUnits i*(Real.exp (-s)-Real.exp (-(c i))))
    (old:Bool×Q)(terminal:Aw)
    (gap:∀x∈H.outside,c30rOriginalF H x<1)
    (F:∀i,StationaryFlow (Ang i))(amp wind:Idx→ℝ)
    (Finst:letI:=B.ch;∀i,IsManifold 𝓘(ℝ,Nov i) ∞ (Ang i))
    (FS:letI:=B.ch;∀i,ContMDiff (RModel.prod 𝓘(ℝ,Nov i)) 𝓘(ℝ,Nov i) ∞
      (fun z:ℝ×Ang i=>(F i).eval z.1 z.2)):
    letI:=B.ch
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    let _ : ChartedSpace SpaceModel D:=C.sameChartedSpace d
    let Z:=W.actualWholePhysicalFill old terminal
    (∀j x,x∈R.physicalRoom (.cap j)→∀s∈S₀,
      Z.actualTensor s (.inr j) (C.chart (.inr j) x)=P.producesIntrinsicCaps.writtenModel j s (C.chart (.inr j) x)) →
    (∀i j s,s∈S₀→∀y,y∈(B.angle i j).source→
      let Dθ:=mfderiv 𝓘(ℝ,Nov i) 𝓘(ℝ,Ω) (B.angle i j) y
      let v:=mfderiv RModel 𝓘(ℝ,Nov i) (fun t:ℝ=>(F i).eval t y) 0 (1:ℝ)
      P.Y ⟨i,j⟩ (s,B.angle i j y)=amp i • Dθ v ∧
      P.W ⟨i,j⟩ (s,B.angle i j y)=wind i • Dθ v) →
    (∀i x,h i≤x→∀y:Ang i,
      let α:=P.timeUnits i*(match P.kind i with
        | .asymptoticallyFlat=>0
        | .nondegenerate=>amp i
        | .degenerate=>amp i+Real.exp (-x)*wind i)
      let C₀:ℝ→M:=fun t=>(N.product (t,(B.log i).symm (x,(F i).eval (-α*t) y))).val
      H.g (C₀ 0) (velocity C₀ 0) (velocity C₀ 0)<0) →
    (∀s∈S₀,∀ (i:Idx)(x:D),x.val.2∈R.side i→R.lo i≤d x.val.2→d x.val.2≤R.hi i→
      h i≤(B.log i x.val.2.val).1→
      ∃j:Ang i,(B.log i x.val.2.val).2∈(B.angle i j).source ∧
        let y:=C.chart (.inr ⟨i,j⟩) x
        let V:=actualAxisRepack.symm (1,L (0,-P.producesIntrinsicCaps.drift ⟨i,j⟩ (s,y)))
        actualFillingPair4 (Z.actualTensor s (.inr ⟨i,j⟩) y) V V<0) →
    ∀ (long:∀i,C30RTod5PhysicalLongRadialBand (φ i) (p i) ((B.base i+h i)/2) (b i) (c i))
      (G:∀i,ℝ×Ang i→D)(O:∀i,Opens (ℝ×Ang i)),
    (∀i,Icc (0:ℝ) 1×ˢ(univ:Set (Ang i))⊆O i ∧
      ContMDiffOn (RModel.prod 𝓘(ℝ,Nov i)) CutModel ∞ (G i) (O i)) →
    (∀i z,z∈O i→
      let t:=(long i).ψ (h i)*(1-2*z.1)
      |t|<1 ∧ (G i z).val.2.val=(B.log i).symm ((long i).extended.symm |t|,z.2) ∧
      (G i z).val.1=(if 0≤t then 1 else -1)*min 1 ((long i).factor*|t|)) →
    ∃ m:Idx→ℝ→ℝ,(∀i,ContDiff ℝ ∞ (m i)) ∧
      ∀s∈S₀,∀i (w:ℝ×Ang i),w.1∈Icc (0:ℝ) 1→
        ∃j,G i w∈(C.chart j).source ∧
          let Y₀:=mfderiv RModel 𝓘(ℝ,Nov i) (fun t:ℝ=>(F i).eval t w.2) 0 (1:ℝ)
          let v:=(-m i w.1) • mfderiv (RModel.prod 𝓘(ℝ,Nov i)) CutModel (G i) w (0,Y₀)
          let U:=actualAxisRepack.symm (1,mfderiv CutModel CutModel (C.chart j) (G i w) v)
          actualFillingPair4 (Z.actualTensor s j (C.chart j (G i w))) U U<0:=by
  classical
  letI:=B.ch
  intro D C cs Z cap field oldTest switchTest long G O smooth exactRead
  letI:ChartedSpace SpaceModel D:=cs
  letI:∀i,IsManifold 𝓘(ℝ,Nov i) ∞ (Ang i):=Finst
  have early:∀i,(B.base i+h i)/2<h i:=fun i=>by linarith only [rh i]
  have earlier:∀i,B.base i<(B.base i+h i)/2:=fun i=>by linarith only [rh i]
  let dep(i:Idx)(t:ℝ):ℝ:=(long i).extended.symm |(long i).ψ (h i)*(1-2*t)|
  have depB (i:Idx)(w:ℝ×Ang i)(wh:w.1∈Icc (0:ℝ) 1):h i≤dep i w.1:=
    (c30rTod5_the_literal_original_depth_of_each_walking_band_stays_past_its_one_fixed_head_and_retains_its_native_physical_phase
      (long i) (h i) (early i) (hc i) w.1 wh).2.2.2.2.1
  have hit (i:Idx)(w:ℝ×Ang i)(wh:w.1∈Icc (0:ℝ) 1):(dep i w.1,w.2)∈(B.log i).target:=by
    rw [B.target i]
    exact ⟨(rh i).trans_le (depB i w wh),mem_univ _⟩
  have atDepth (i:Idx)(w:ℝ×Ang i)(wv:w∈O i)(wh:w.1∈Icc (0:ℝ) 1):
      B.log i (G i w).val.2.val=(dep i w.1,w.2):=by
    rw [(exactRead i w wv).2.1]
    exact (B.log i).right_inv (hit i w wh)
  have side (i:Idx)(w:ℝ×Ang i)(wv:w∈O i)(wh:w.1∈Icc (0:ℝ) 1):(G i w).val.2∈R.side i:=by
    rw [sides i]
    change (G i w).val.2.val∈(B.log i).source
    rw [(exactRead i w wv).2.1]
    exact (B.log i).map_target (hit i w wh)
  let ξ(i:Idx)(x:ℝ):ℝ:=(long i).factor*((long i).ψ (h i)*(1-2*x))
  let m(i:Idx)(x:ℝ):ℝ:=c30rTod5TrueCapPhaseSpeed (P.kind i) (P.timeUnits i) (P.scale i)
    (P.gapUnits i) (amp i) (wind i) (ξ i x)
  have ms(i:Idx):ContDiff ℝ ∞ (m i):=
    ((c30rTod5_true_cap_phase_speed_is_smooth_and_unchanged_by_exchange_of_the_actual_copies
        (P.kind i) (P.timeUnits i) (P.scale i) (P.gapUnits i) (amp i) (wind i) (P.scalePos i)).1.comp
      (contDiff_const.mul (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_id)))))
  refine ⟨m,ms,?_⟩
  intro s hs
  have signs:=c30rTod5_each_true_closed_shoulder_can_choose_its_own_actual_receiving_angle_and_pays_the_complete_cofinal_signed_band
    W P old terminal s hs (W.band hs) gap B.log B.base (fun i=>(B.base i+h i)/2) b c h earlier B.target φ p price long
    B.angle (fun i y=>⟨y,B.angleCover i y⟩) B.angleSmooth src rd labels sides small G O exactRead F FS amp wind
    (fun i=>(smooth i).2) (fun j x h=>cap j x h s hs) (fun i j=>field i j s hs)
    (by
      intro i w wi wb u raw C₀
      have hg:R.hi i<d (G i w).val.2:=by
        apply lt_of_not_ge
        intro bad
        exact raw.2 (mem_iUnion.mpr ⟨i,side i w wi wb,bad⟩)
      have hz:d (G i w).val.2=min 1 |ξ i w.1|:=by
        let z:ℝ:=(long i).ψ (h i)*(1-2*w.1)
        have eq: (G i w).val.1=(if 0≤z then (1:ℝ) else -1)*min 1 ((long i).factor*|z|):=(exactRead i w wi).2.2
        have p:0≤min 1 ((long i).factor*|z|):=le_min zero_le_one (mul_nonneg (long i).positiveFactor.le (abs_nonneg _))
        rw [←actualFillingDouble_abs_coordinate d A.dnonneg (G i w),eq,abs_mul,abs_of_nonneg p]
        have a:|(if 0≤z then (1:ℝ) else -1)|=1:=by split <;> norm_num
        rw [a,one_mul]
        change min 1 ((long i).factor*|z|)=min 1 |(long i).factor*z|
        exact congrArg (min 1) (((abs_mul (long i).factor z).trans
          (congrArg (fun t:ℝ=>t*|z|) (abs_of_pos (long i).positiveFactor))).symm)
      have same:m i w.1=P.timeUnits i*(match P.kind i with
        | .asymptoticallyFlat=>0
        | .nondegenerate=>amp i
        | .degenerate=>amp i+Real.exp (-dep i w.1)*wind i):=by
        cases eqK:P.kind i with
        | asymptoticallyFlat => simp [m,c30rTod5TrueCapPhaseSpeed,eqK]
        | nondegenerate => simp [m,c30rTod5TrueCapPhaseSpeed,eqK]
        | degenerate =>
          obtain ⟨hi,scale,read⟩:=scaledInner i eqK
          have exactSpeed := c30rTod5_the_old_part_of_the_true_long_band_reads_its_literal_unrounded_phase_at_its_own_original_end_depth
            (long i) .degenerate (P.timeUnits i) (amp i) (wind i) (P.gapUnits i) (P.scale i) w.1
            (P.gapUnitsPos i) (P.scalePos i) (h i) (early i) (hc i) wb (d (G i w).val.2)
            (by rw [←hi];exact hg) (fun _=>⟨scale,read⟩) hz.le
          simpa only [m,ξ,dep,eqK] using exactSpeed
      have Id:C₀=(fun t:ℝ=>(N.product (t,(B.log i).symm (dep i w.1,(F i).eval
        (-(P.timeUnits i*(match P.kind i with
          | .asymptoticallyFlat=>0
          | .nondegenerate=>amp i
          | .degenerate=>amp i+Real.exp (-dep i w.1)*wind i))*t) w.2))).val):=by
        funext t
        change (N.product (t,(B.log i).symm (dep i w.1,(F i).eval (-(m i w.1)*t) w.2))).val=_
        rw [same]
      change H.g (C₀ 0) (velocity C₀ 0) (velocity C₀ 0)<0
      rw [Id]
      exact oldTest i (dep i w.1) (depB i w wb) w.2)
    (by
      intro i w wi wb lo hi
      have atD:=atDepth i w wi wb
      obtain ⟨j,src,paid⟩:=switchTest s hs i (G i w) (side i w wi wb) lo hi
        (by rw [atD];exact depB i w wb)
      exact ⟨j,by rwa [atD] at src,fun _ _=>paid⟩)
  exact fun i w wb=>signs.2 i w ((smooth i).1 ⟨wb,mem_univ _⟩) wb
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_long_bands_pay_all4_native_velocity_signs_from_the_real_unrounded_original_phase_and_their_own_genuine_receiving_shoulders
