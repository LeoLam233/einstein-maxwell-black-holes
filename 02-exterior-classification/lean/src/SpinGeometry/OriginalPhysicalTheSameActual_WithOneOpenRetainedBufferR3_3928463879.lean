import C30RSeatSpin.OriginalPhysicalTheTwoActualInnerMaterialClocksPayTheirOwnAbsoluteNativeAngles
import C30RTod5TheAlreadyCountedZeroGravityEndSuppliesOneActualFixedAlphaMeasurementBaseBeforeAnyLateNativeRoot

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Matrix MeasureTheory ContinuousLinearMap
open C30RSeatEnds ClassificationInput WedgeEdge Tod3.Recovery Tod3.SpinWeak Tod3.StationaryPrimitive
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "SM" => SpaceModel
local notation "ST" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₃" => (RModel.prod I₂)

variable {M S C I:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M]
  [MeasurableSpace M][BorelSpace M][ChartedSpace ST M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SM S][IsManifold CutModel ∞ S]
  [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C][CompactSpace C][PreconnectedSpace C][Nonempty C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H
local instance c30rTod2SameAllFixedExtremeRootOrbitChart : ChartedSpace SM Q:=H.actualOrbitChartedSpace
local instance c30rTod2SameAllFixedExtremeRootOrbitSmooth : IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold

set_option maxHeartbeats 0 in
/-- The radius and affine angle budget are chosen uniformly over every
already existing solution on one positive band, rather than after choosing
a root sequence. Every indexed item passed to the material pressure estimate
is one actual retained root, with its own full open strip. -/
theorem c30rTod2_every_actual_root_of_the_same_fixed_band_pays_the_whole_degenerate_native_sphere_at_one_late_cutoff
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (E:ℕ→Type*)[∀n,TopologicalSpace (E n)][∀n,T2Space (E n)][∀n,SecondCountableTopology (E n)]
    [∀n,ChartedSpace SM (E n)][∀n,IsManifold CutModel ∞ (E n)][∀n,CompactSpace (E n)]
    [∀n,PreconnectedSpace (E n)][∀n,MeasurableSpace (E n)][∀n,BorelSpace (E n)][∀n,Nonempty (E n)]
    (A:∀n,ActualSpatialMetricAtlas (E n))(F:∀n,C30RTod5ActualSameFillingSharpFamily (A n))
    (P:∀n,OpenPartialHomeomorph Q (E n))(δ:ℝ)(dp:0≤δ)
    (base:∀n,E n)
    (he:∀n p,ContMDiffOn 𝓘(ℝ,SM) CutModel ∞ ((A n).chart p).symm ((A n).chart p).target)
    (lor:∀n s,s∈Icc δ (1:ℝ)→∀p y,y∈((A n).chart p).target→∃L:ST≃L[ℝ]ST,∀z w,
       actualFillingPair4 ((F n).G s p y) z w=graphMinkowskiPair (L z) (L w))
    (reg:∀n s,s∈Icc δ (1:ℝ)→∀p∈(P n).source,∀q∈(P n).source,q∈(extChartAt CutModel p).source→
       let k:=extChartAt CutModel p
       P n q∈((A n).chart (P n p)).source ∧ (A n).chart (P n p) (P n q)=k q ∧ ∀t:ℝ,
         ((F n).nativeSharp s).metricAt 0 (P n p) (actualAxisRepack.symm (t,k q))=
           c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,k q)))
    (raw:∀x∈H.outside,c30rOriginalF H x<1)
    (time:M→ℝ)(timeRead:∀p:H.actualOutsideOpen,N.product.symm p=(time p.val,H.actualOrbitProjection p))
    (e:OpenPartialHomeomorph Q (ℝ×C))(rot:StationaryFlow C)(low b l:ℝ)(lb:l≤b)(bp:0≤b)
    (ge:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e rot l)
    (small:Real.exp (-b)≤ge.d)(et:e.target=Ioi low×ˢ(univ:Set C))
    (es:ContMDiffOn I₃ CutModel ∞ e.symm e.target)
    (B:ℝ)(Bp:0≤B)
    (height:∀n s,s∈Icc δ (1:ℝ)→∀u:E n→ᵇℝ,C30RTod5ActualNormalizedSharpZero (F n) (base n) s u→
       ∀z≥b,∀y:C,(z,y)∈e.target→e.symm (z,y)∈(P n).source→
       |u (P n (e.symm (z,y)))|≤B+17*(Real.exp (-z))^(-(1/2:ℝ)))
    (lateBuffer:∀ρ∈Ioo (0:ℝ) (min (Real.exp (-b)) (Real.exp (-low))/5),
       ∀ᶠ n in atTop,∀z∈c30rTod5TrueExtremeFixedScaleLogWindow ρ,∀y:C,
         (z,y)∈e.target ∧ e.symm (z,y)∈(P n).source)
    (η:ℝ)(ηp:0<η):
    ∃width>0,∀ρ∈Ioo (0:ℝ) width,∃m≥1,
      ∀ᶠ n in atTop,∀s∈Icc δ (1:ℝ),∀u:E n→ᵇℝ,∀sol:C30RTod5ActualNormalizedSharpZero (F n) (base n) s u,
        ∀p∈e.source,(e p).1= -Real.log ρ→
          let pc:=actualFillingCenteredNativePressure (A n) ((F n).nativeSharp s) 0 (P n p) (u∘((A n).chart (P n p)).symm)
          let L:=c30rTod2OriginalStationaryComparisonL N Qe s ((P n).symm (P n p))
          let uc(p:E n):ContDiffOn ℝ 2 (u∘((A n).chart p).symm) ((A n).chart p).target:=
            (contMDiffOn_iff_contDiffOn.mp (sol.1.comp_contMDiffOn (he n p))).of_le (by simp)
          p∈(P n).source ∧ |L^((1:ℝ)/3)/Real.sqrt pc|≤η ∧
          (0<actualFillingCenteredNativePressure (A n) ((F n).nativeSharp s) 0 (P n p)
             ((fun _=>0)∘((A n).chart (P n p)).symm)→
            |(((F n).nativeSharp s).registerSameHeight 0 u uc sol.2.2.1).writtenFixedComparisonAngle
              (fun _=>0) (P n p) ((A n).chart (P n p) (P n p))|≤m) ∧
          c30rOriginalF H (N.product (0,p)).val≤1/2:=by
  classical
  let pre:=min (Real.exp (-b)) (Real.exp (-low))/5
  have pp:0<pre:=div_pos (lt_min (Real.exp_pos _) (Real.exp_pos _)) (by norm_num)
  let R(n:ℕ):=Σ s:Icc δ (1:ℝ),{u:E n→ᵇℝ//C30RTod5ActualNormalizedSharpZero (F n) (base n) s.val u}
  let Id:=Σ n:ℕ,Σ r:R n,{ε : Ioo (0:ℝ) pre//∀z∈c30rTod5TrueExtremeFixedScaleLogWindow ε.val,∀y:C,
        (z,y)∈e.target ∧ e.symm (z,y)∈(P n).source}
  let σ:=orientedStationaryTime ge.up 1
  have sig:σ^2=1:=by dsimp only [σ];cases ge.up <;> norm_num [orientedStationaryTime]
  let eps(v:Id):ℝ:=v.2.2.val.val
  have epos(v:Id):0<eps v:=v.2.2.val.property.1
  have elim(v:Id):5*eps v<Real.exp (-b):=by
    have x:eps v<pre:=v.2.2.val.property.2
    dsimp only [pre] at x
    exact ((by
      rw [mul_comm]
      exact (lt_div_iff₀ (by norm_num:(0:ℝ)<5)).mp x):
      5*eps v<min (Real.exp (-b)) (Real.exp (-low))).trans_le (min_le_left _ _)
  have β(v:Id)(z:ℝ)(zz:z∈c30rTod5TrueExtremeFixedScaleLogWindow (eps v)):b≤z:=by
    have h:=Real.log_lt_log (mul_pos (by norm_num:(0:ℝ)<5) (epos v)) (elim v)
    rw [Real.log_exp] at h
    exact (lt_trans (by linarith only [h]:b< -Real.log (5*eps v)) zz.1).le
  let s (v:Id):ℝ:=v.2.1.1.val
  have sb(v:Id):s v∈Icc δ (1:ℝ):=v.2.1.1.property
  have si(v:Id):s v∈Icc (0:ℝ) 1:=⟨dp.trans (sb v).1,(sb v).2⟩
  let u (v:Id):E v.1→ᵇℝ:=v.2.1.2.val
  have so(v:Id):C30RTod5ActualNormalizedSharpZero (F v.1) (base v.1) (s v) (u v):=v.2.1.2.property
  obtain ⟨h,width,wp,wpre,prices⟩:=
    c30rTod5_every_admitted_cofinal_extreme_native_root_pays_its_own_whole_fixed_sphere_from_one_true_material_roof
      N Qe (fun v:Id=>E v.1) (fun v=>A v.1) (fun v=>F v.1) (fun v=>P v.1) s si
      (fun v=>base v.1) u so (fun v=>he v.1) (fun v=>lor v.1 (s v) (sb v)) raw time timeRead e low b l
      ge.η ge.d ge.R B lb bp ge.ηp ge.Rp small ge.accepted Bp et ge.up ge.J ge.Γ ge.Φ rot ge.W ge.T
      ge.rS ge.φS ge.φ₀ ge.φa ge.drift ge.boundΓ ge.invP ge.invΦ ge.commute es ge.inverseAngle
      eps (fun v:Id=>v.1) epos elim (fun v=>v.2.2.property)
      (fun v z zz y=>let p:=v.2.2.property z zz y; height v.1 (s v) (sb v) (u v) (so v) z (β v z zz) y p.1 p.2)
      (fun v p q hp hq ext=>reg v.1 (s v) (sb v) p hp q hq ext)
      η pre ηp pp ge.flight ge.event (fun v=>ge.travel (s v) (si v)) ge.raw
  refine ⟨width,wp,?_⟩
  intro ρ hr
  obtain ⟨N₀,m,mp,read⟩:=prices ρ hr
  refine ⟨m,mp,?_⟩
  filter_upwards [lateBuffer ρ ⟨hr.1,hr.2.trans_le wpre⟩,eventually_ge_atTop N₀] with n window late
  intro r rr v sol p pE rEq pc L uc
  let item:Id:=⟨n,⟨⟨⟨r,rr⟩,⟨v,sol⟩⟩,⟨⟨ρ,⟨hr.1,hr.2.trans_le wpre⟩⟩,window⟩⟩⟩
  have used:=read item late (show eps item=ρ from rfl) p ⟨pE,rEq⟩
  obtain ⟨lap,_,lowClock,i,angleFoot,jet,angle,qEq,_,_⟩:=used
  let x:=c30rTod5ExtremeRatioOneSpatialFoot
    (chartAt Ω i (ge.Φ (rot.eval (σ*(v (P n p))) (e p).2,ρ*(σ*(v (P n p)))))) 
  have data:C30RTod2ExtremeNativeAngleDataAtOriginalMark N Qe (P n) r v e rot ge.Φ σ ρ (h item) p i x m:=
    ⟨qEq,jet.2.1,jet.2.2.1,jet.2.2.2.1,jet.2.2.2.2.1,jet.2.2.2.2.2.1,
      jet.2.2.2.2.2.2.1,jet.2.2.2.2.2.2.2,angle⟩
  have pP:p∈(P n).source:=qEq ▸ jet.1
  refine ⟨pP,lap.le,?_,lowClock⟩
  intro zero
  exact c30rTod2_the_same_physical_fixed_alpha_angular_measurement_pays_its_true_native_absolute_affine_angle
    N Qe (A n) (F n) (P n) r v uc sol.2.2.1 p pP e rot ge.Φ σ ρ sig hr.1 (h item) i x m (reg n r rr p pP) zero data

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_every_actual_root_of_the_same_fixed_band_pays_the_whole_degenerate_native_sphere_at_one_late_cutoff
