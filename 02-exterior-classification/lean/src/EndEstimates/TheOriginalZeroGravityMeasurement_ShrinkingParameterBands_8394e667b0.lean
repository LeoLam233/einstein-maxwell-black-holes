import C30RTod5TheAlreadyCountedZeroGravityEndSuppliesOneActualFixedAlphaMeasurementBaseBeforeAnyLateNativeRoot
import C30RSeatSpin.OriginalPhysicalTheTwoActualInnerMaterialClocksPayTheirOwnAbsoluteNativeAngles

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open C30RSeatEnds Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
universe uM uS uD
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][T2Space M][SecondCountableTopology M]
  [MeasurableSpace M][BorelSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q₀" => C30RBase H
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local instance c30rTod6UncutExtremeBandChart : ChartedSpace SpaceModel Q₀:=H.actualOrbitChartedSpace
local instance c30rTod6UncutExtremeBandSmooth : IsManifold CutModel ∞ Q₀:=H.actualOrbitIsManifold

/-- On a fixed physical logarithmic window the entire compact angular body is
retained eventually. The threshold depends on that radius but not on its angle.
The early truncations need no invented roof, phase, or normal. -/
private theorem originalCompactLogWindowEventuallyRetained6
    {C X:Type*}[TopologicalSpace C][CompactSpace C][TopologicalSpace X]
    (e:OpenPartialHomeomorph X (ℝ×C))(low b ε:ℝ)(er:e.target=Ioi low×ˢ(univ:Set C))
    (lo:low≤b)(ep:0<ε)(small:5*ε<Real.exp (-b))
    (D:ℕ→Set X)(kept:∀E:Set X,IsCompact E→∀ᶠn in atTop,E⊆D n):
    ∀ᶠn in atTop,∀z∈c30rTod5TrueExtremeFixedScaleLogWindow ε,∀y:C,
       (z,y)∈e.target ∧ e.symm (z,y)∈D n ∧ b≤z ∧ (e (e.symm (z,y))).1=z:=by
  let a:= -Real.log (5*ε)
  let a':= -Real.log (ε/5)
  have ba:b<a:=by
    have s:=Real.log_lt_log (mul_pos (by norm_num) ep) small
    rw [Real.log_exp] at s
    dsimp only [a];linarith only [s]
  let K:Set (ℝ×C):=Icc a a' ×ˢ univ
  have kc:IsCompact K:=isCompact_Icc.prod isCompact_univ
  have domain:K⊆e.target:=by
    intro z hz
    rw [er]
    exact ⟨(lo.trans_lt ba).trans_le hz.1.1,mem_univ _⟩
  have late:=kept (e.symm '' K) (kc.image_of_continuousOn (e.continuousOn_symm.mono domain))
  filter_upwards [late] with n hn z hz y
  have zK:(z,y)∈K:=⟨⟨hz.1.le,hz.2.le⟩,mem_univ _⟩
  have yt:=domain zK
  exact ⟨yt,hn ⟨(z,y),zK,rfl⟩,ba.le.trans hz.1.le,congrArg Prod.fst (e.right_inv yt)⟩

/-- At a retained original orbit the same measured *physical* affine pressure
is already the native zero-comparison pressure. No assertion that a receding
compact switch still lies at a fixed radius is used. -/
private theorem sameTrueMovingOriginalAffineSlotIsNativeZeroPressure6
    {D:Type*}[TopologicalSpace D](N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A)(P:OpenPartialHomeomorph Q₀ D)
    (s:ℝ)(p:Q₀)
    (mark:A.chart (P p) (P p)=extChartAt CutModel p p)
    (field:(F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (0,extChartAt CutModel p p))=
       c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (0,extChartAt CutModel p p)))
    (positive:0<graphActualClockSquare (c30rGSharpFromOriginal N Qe p s) (axisRead 0)
      (c30rTod5OriginalLiftAt H p p 0)):
    0<actualFillingCenteredNativePressure A (F.nativeSharp s) 0 (P p) ((fun _=>0)∘(A.chart (P p)).symm):=by
  apply c30rTod2_the_original_temporal_slot_at_one_true_native_center_pays_its_literal_zero_height_pressure A F s (P p)
  have m: F.G s (P p) (A.chart (P p) (P p))=
        c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (0,extChartAt CutModel p p)):=by
    rw [mark,←F.nativeSharpReadsAllOriginalMetricSlots s 0 (P p) (extChartAt CutModel p p)]
    simpa only [ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply] using field
  rw [m]
  rw [c30rTod5_the_actual_affine_time_covector_has_exactly_the_negative_inverse_time_slot_of_its_written_physical_metric] at positive
  exact neg_pos.mp positive

/-- A single actual zero-gravity measurement base is fixed before the roots.
The admissible index is the pair (genuine filling, genuine physical radius)
for which the full original tube is present. At each small real radius all
late members are admissible. The physical base lapse, the zero-time Killing
factor, and the registered affine angle at every mark all belong to the same
root, with arbitrary moving positive parameter bands allowed. -/
theorem c30rTod6_the_same_actual_extreme_measurement_chamber_pays_every_small_real_sphere_on_its_own_varying_band_roots_with_one_threshold_for_the_whole_original_angle
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C][CompactSpace C][PreconnectedSpace C][Nonempty C]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (D:ℕ→Type uD)[∀n,TopologicalSpace (D n)][∀n,T2Space (D n)][∀n,SecondCountableTopology (D n)]
    [∀n,MeasurableSpace (D n)][∀n,BorelSpace (D n)][∀n,Nonempty (D n)][∀n,CompactSpace (D n)][∀n,PreconnectedSpace (D n)]
    [∀n,ChartedSpace SpaceModel (D n)][∀n,IsManifold CutModel ∞ (D n)]
    (A:∀n,ActualSpatialMetricAtlas (D n))(F:∀n,C30RTod5ActualSameFillingSharpFamily (A n))
    (P:∀n,OpenPartialHomeomorph Q₀ (D n))(s:ℕ→ℝ)(ss:∀n,s n∈Icc (0:ℝ) 1)
    (ref:∀n,D n)(u:∀n,D n→ᵇℝ)(root:∀n,C30RTod5ActualNormalizedSharpZero (F n) (ref n) (s n) (u n))
    (ac:∀n p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ ((A n).chart p).symm ((A n).chart p).target)
    (lor:∀n p y,y∈((A n).chart p).target→∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀a b,
        actualFillingPair4 ((F n).G (s n) p y) a b=graphMinkowskiPair (L a) (L b))
    (raw:∀x∈H.outside,c30rOriginalF H x<1)
    (time:M→ℝ)(timeRead:∀z:H.actualOutsideOpen,N.product.symm z=(time z.val,H.actualOrbitProjection z))
    (e:OpenPartialHomeomorph Q₀ (ℝ×C))(low l b B:ℝ)(rot:StationaryFlow C)
    (base:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e rot l)
    (et:e.target=Ioi low×ˢ(univ:Set C))(es:ContMDiffOn (RModel.prod I₂) CutModel ∞ e.symm e.target)
    (lb:l≤b)(lo:low≤b)(bp:0≤b)(ed:Real.exp (-b)≤base.d)(Bp:0≤B)
    (kept:∀K:Set Q₀,IsCompact K→∀ᶠn in atTop,K⊆(P n).source)
    (height:∀ᶠn in atTop,∀p∈(P n).source,p∈e.source→b≤(e p).1→
       |u n (P n p)|≤B+17*(Real.exp (-(e p).1))^(-(1/2:ℝ)))
    (reg:∀n p v,p∈(P n).source→v∈(P n).source→v∈(extChartAt CutModel p).source→
        P n v∈((A n).chart (P n p)).source ∧ (A n).chart (P n p) (P n v)=extChartAt CutModel p v ∧
        ∀t:ℝ,((F n).nativeSharp (s n)).metricAt 0 (P n p) (actualAxisRepack.symm (t,extChartAt CutModel p v))=
          c30rGSharpFromOriginal N Qe p (s n) (actualAxisRepack.symm (t,extChartAt CutModel p v)))
    (aff:∃r>0,∀ρ∈Ioo (0:ℝ) r,∀p∈e.source,(e p).1= -Real.log ρ→∀s∈Icc (0:ℝ) 1,
       0<graphActualClockSquare (c30rGSharpFromOriginal N Qe p s) (axisRead 0) (c30rTod5OriginalLiftAt H p p 0)):
    let uc:∀n (p:D n),ContDiffOn ℝ 2 (u n∘((A n).chart p).symm) ((A n).chart p).target:=
        fun n p=>(contMDiffOn_iff_contDiffOn.mp ((root n).1.comp_contMDiffOn (ac n p))).of_le (by simp)
    let rg:=fun n=>((F n).nativeSharp (s n)).registerSameHeight 0 (u n) (uc n) (root n).2.2.1
    let Nb:=fun (n:ℕ)(p:Q₀)=>(c30rTod2OriginalStationaryComparisonL N Qe (s n) ((P n).symm (P n p)))^(1/3:ℝ)/
       Real.sqrt (actualFillingCenteredNativePressure (A n) ((F n).nativeSharp (s n)) 0 (P n p) (u n∘((A n).chart (P n p)).symm))
    ∀η>0,∃r>0,∀ρ∈Ioo (0:ℝ) r,∃m≥0,∀ᶠn in atTop,∀p∈e.source,(e p).1= -Real.log ρ→
       |Nb n p|≤η ∧ |(rg n).writtenFixedComparisonAngle (fun _=>0) (P n p) ((A n).chart (P n p) (P n p))|≤m ∧
       c30rOriginalF H (N.product (0,p)).val≤1/2:=by
  classical
  intro uc rg Nb η ηp
  let ready(n:ℕ)(ρ:ℝ):Prop:=0<ρ ∧ 5*ρ<Real.exp (-b) ∧
     ∀z∈c30rTod5TrueExtremeFixedScaleLogWindow ρ,∀y:C,
       (z,y)∈e.target ∧ e.symm (z,y)∈(P n).source ∧ |u n (P n (e.symm (z,y)))|≤B+17*(Real.exp (-z))^(-(1/2:ℝ))
  let Ix:Type:= { v:ℕ×ℝ // ready v.1 v.2 }
  let rawIndex(v:Ix):ℕ:=v.val.1
  let scale(v:Ix):ℝ:=v.val.2
  have usable(ρ:ℝ)(ep:0<ρ)(hp:5*ρ<Real.exp (-b)):∀ᶠn in atTop,ready n ρ:=by
    have all:=originalCompactLogWindowEventuallyRetained6 e low b ρ et lo ep hp (fun n=>(P n).source) kept
    filter_upwards [all,height] with n inside bound
    refine ⟨ep,hp,?_⟩
    intro z hz y
    obtain ⟨ey,py,bz,same⟩:=inside z hz y
    have sy: e.symm (z,y)∈e.source:=e.map_target ey
    have h:=bound (e.symm (z,y)) py sy (same.symm ▸ bz)
    rw [same] at h
    exact ⟨ey,py,h⟩
  have localAt(v:Ix)(p y:Q₀)(pp:p∈(P (rawIndex v)).source)(hy:y∈(P (rawIndex v)).source)
      (yc:y∈(extChartAt CutModel p).source):=reg (rawIndex v) p y pp hy yc
  obtain ⟨ar,arp,affine⟩:=aff
  let pre:=min ar (Real.exp (-b)/5)
  have prep:0<pre:=lt_min arp (div_pos (Real.exp_pos _) (by norm_num))
  obtain ⟨h,sm,smp,size,whole⟩:=
    c30rTod5_every_admitted_cofinal_extreme_native_root_pays_its_own_whole_fixed_sphere_from_one_true_material_roof
      N Qe (fun v:Ix=>D (rawIndex v)) (fun v=>A (rawIndex v)) (fun v=>F (rawIndex v)) (fun v=>P (rawIndex v))
      (fun v=>s (rawIndex v)) (fun v=>ss (rawIndex v)) (fun v=>ref (rawIndex v)) (fun v=>u (rawIndex v))
      (fun v=>root (rawIndex v)) (fun v=>ac (rawIndex v)) (fun v=>lor (rawIndex v)) raw time timeRead
      e low b l base.η base.d base.R B lb bp base.ηp base.Rp ed base.accepted Bp et
      base.up base.J base.Γ base.Φ rot base.W base.T base.rS base.φS base.φ₀ base.φa base.drift base.boundΓ
      base.invP base.invΦ base.commute es base.inverseAngle scale rawIndex
      (fun v=>v.property.1) (fun v=>v.property.2.1) (fun v z hz y=>⟨(v.property.2.2 z hz y).1,(v.property.2.2 z hz y).2.1⟩)
      (fun v z hz y=>(v.property.2.2 z hz y).2.2) localAt η pre ηp prep base.flight base.event
      (fun v=>base.travel _ (ss (rawIndex v))) base.raw
  refine ⟨sm,smp,?_⟩
  intro ρ hr
  have small:5*ρ<Real.exp (-b):=by
    have ltr:=hr.2.trans_le (size.trans (min_le_right _ _))
    rw [mul_comm];exact (lt_div_iff₀ (by norm_num : (0:ℝ)<5)).mp ltr
  obtain ⟨n₀,m,mp,read⟩:=whole ρ hr
  refine ⟨m,zero_le_one.trans mp,?_⟩
  filter_upwards [eventually_ge_atTop n₀,usable ρ hr.1 small] with n nn readyNow p pe depth
  let v:Ix:=⟨(n,ρ),readyNow⟩
  obtain ⟨lapse,_,fsmall,i,_,room,angle,qz,_,_⟩:=read v nn rfl p ⟨pe,depth⟩
  obtain ⟨pIn,wc,qc,roof,det,sym,one,orth⟩:=room
  have pp:p∈(P n).source:=qz ▸ pIn
  have center:=reg n p p pp pp (mem_extChartAt_source p)
  have nativeP:=sameTrueMovingOriginalAffineSlotIsNativeZeroPressure6 N Qe (A n) (F n) (P n) (s n) p center.2.1
      (center.2.2 0) (affine ρ ⟨hr.1,hr.2.trans_le (size.trans (min_le_left _ _))⟩ p pe depth _ (ss n))
  refine ⟨lapse.le,?_,fsmall⟩
  have sig:(orientedStationaryTime base.up 1)^2=1:=by cases base.up <;> norm_num [orientedStationaryTime]
  apply c30rTod2_the_same_physical_fixed_alpha_angular_measurement_pays_its_true_native_absolute_affine_angle
    N Qe (A n) (F n) (P n) (s n) (u n) (uc n) (root n).2.2.1 p pp e rot base.Φ
    (orientedStationaryTime base.up 1) ρ sig hr.1 (h v) i _ m (fun y hy hS=>reg n p y pp hy hS) nativeP
  exact ⟨qz,wc,qc,roof,det,sym,one,orth,angle⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_actual_extreme_measurement_chamber_pays_every_small_real_sphere_on_its_own_varying_band_roots_with_one_threshold_for_the_whole_original_angle
