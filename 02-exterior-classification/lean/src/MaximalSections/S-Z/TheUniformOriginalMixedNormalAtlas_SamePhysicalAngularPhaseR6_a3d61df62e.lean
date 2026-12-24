import C30RTod5TheFixedNativeRindlerLimitPaysTheTimelikeActualInstalledNondegenerateSwitchOnBothSignedPagesAtEveryLateCut
import C30RTod5TheActualMixedStationaryChartAndItsSignedTravelCoframeReadTheVerySameFourOriginalRindlerColumnsR5

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M U J I:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ U][Fintype I]
  {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}

/-- One genuine compact angle room fixes the width for all subsequent
late fillings. Once the stationary writer of an actual switch is read
in its own two-normal room, its actual co-rotating time direction is
timelike in the blended metric, with either real signed radial leg. -/
theorem c30rTod5_the_same_mixed_angle_room_and_its_actual_raw_writer_pay_uniform_timelikeness_of_the_installed_switch
    {Y:Type*}[TopologicalSpace Y](G:Ω×Y → M)(κ:ℝ)(kp:0<κ)
    (B:∀i:Y,OriginalCountedPhysicalRindlerPatch H G κ i)(k:Y)
    (E₀:Set Y)(EC:IsCompact E₀)(Em:E₀⊆(B k).near)
    (dθ:∀ q∈E₀,DifferentiableAt ℝ ((B q).θ∘(B k).θ.symm:Ω → Ω) ((B k).θ q))
    (pos:∀q∈E₀,∀u:Ω,u≠0 → 0<c30rTod5GenuineMixedLimitingAngularGram (B k).g ((B k).θ q) u u):
    ∃η>0,∀ {K:Set (C30RBase H)}{d:K → ℝ}
      {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) J Ω}
      {L:(ℝ×Ω)≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L I}{S₀:Set ℝ}
      (D:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Qe A L R S₀)
      (P:C30RTod5OriginalAngularCapSeed R S₀),
      (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j) → 
      ∀(old:Bool×C30RBase H)(terminal j:J)(p:Bool×C30RBase H)(x:ActualFillingDouble d)
        (q:Y)(b dr sign:ℝ)(rad:ℝ → ℝ)(P₀:ℝ×Ω → Ω)(DP:(ℝ×Ω)→L[ℝ]Ω)(V:E → M),
      let C:=A.closedWrittenDoubleCover.repackNative L
      let source:=(W.physicalRoomBook old terminal).physicalFilling
      let y:=(C.chart (.inr j)) x
      let F:=P.producesIntrinsicCaps
      let i:=R.label j
      let ρ:=c30rTod5ActualRoundedRadiusOfExistingCap P j y
      let θ:=(B k).θ q
      let γ:=c30rTod5GenuineMixedLimitingAngularGram (B k).g θ
      let z:=actualAxisRepack.symm (0,L (b,θ))
      let Z:=W.actualWholePhysicalFill old terminal
      x∈source.room (.switch j p) → q∈E₀ → ρ∈Ioo 0 η →  y=L (b,θ) → 
      P.kind i=.nondegenerate → P.κ i=κ → P.timeUnits i=1 → 
      P.Γ j (1,(L.symm y).2)=1 → P.γ j (1,(L.symm y).2)=γ → 
      sign^2=1 → dr⁻¹=sign*P.gapUnits i → rad b=ρ → HasDerivAt rad dr b → 
      HasFDerivAt P₀ DP (0,θ) → (∀ᶠ v in 𝓝 θ,P₀ (0,v)=v) → 
      DP (1,0)=F.drift j (1,y) → 
      V=ᶠ[𝓝 z] ((B k).X∘c30rTod5LiteralSignedMixedRindlerTransition L κ rad P₀) → 
      source.G (.switch j p) 1 y=restMassActualNativeSpacetimeTensorPull V H.g z → 
      let u:=actualAxisRepack.symm ((1:ℝ),L (0,-F.drift j (1,y)))
      actualFillingPair4 (Z.actualTensor 1 (.inr j) y) u u<0 :=by
  let γ(q:Y):Ω→L[ℝ]Ω→L[ℝ]ℝ:=c30rTod5GenuineMixedLimitingAngularGram (B k).g ((B k).θ q)
  have sym(q:Y)(Q:q∈E₀)(v w:Ω):γ q v w=γ q w v:=
    (c30rTod5_the_single_true_mixed_rindler_chart_writes_a_smooth_symmetric_screen_positive_at_its_own_original_label
      H G κ (B k)).2.1 q (Em Q) v w
  obtain ⟨mc,inv,near⟩:=
    c30rTod5_the_same_mixed_end_supplies_the_uniform_full_gram_price_for_its_native_rindler_cap_on_every_compact_subroom
      H G κ kp B k E₀ EC Em dθ pos
  obtain ⟨ε,ep,switch⟩:=
    c30rTod5_the_literal_fixed_rindler_cap_pays_the_timelike_interpolation_on_both_original_signed_copies
      (H:=H) (τ:=τ) (I:=I) (J:=J) E₀ EC κ γ sym mc inv
  obtain ⟨η,ηp,_,close⟩:=near ε ep
  refine ⟨η,ηp,?_⟩
  intro K d A L R S₀ D Qe W P installed old terminal j p x q b dr sign rad P₀ DP V C source y F i ρ θ γq z Z xs qs rp yread kind gk pt root screen sign2 drread rb rd pd pz rot eq raw u
  have dr0:dr≠0:=by
    have sq:sign≠0:=by intro hg;rw [hg] at sign2;norm_num at sign2
    have R:dr⁻¹≠0:=drread.symm ▸ mul_ne_zero sq (P.gapUnitsPos i).ne'
    exact fun h=>R (by simp [h])
  let a:=c30rTod5CanonicalTravelSlots.symm (ρ,ρ,θ)
  have readA:a=c30rTod5GenuineMixedAngularInjection θ + ρ • (eAxis 0+eAxis 1):=by
    apply PiLp.ext
    intro f
    fin_cases f <;> simp [a,c30rTod5CanonicalTravelSlots,c30rTod5GenuineMixedAngularInjection,eAxis] <;> rfl
  have result:=close q qs ρ rp (0:ℝ)
  have oa:a∈(B k).O:=readA.symm ▸ result.1
  have xx:MDifferentiableAt STModel STModel (B k).X a:=
    ((B k).positive_room a oa (show 0<a 0 from rp.1) (show 0<a 1 from rp.1)).1.1.mdifferentiableAt (by simp)
  have price:dist (c30rTod5MixedNativeTravelGram κ
      (restMassActualNativeSpacetimeTensorPull (B k).X H.g) a)
      (c30rTod5NormalizedMixedRindlerFourMatrix κ (γ q))<ε:=by
    rw [readA]
    have Eq : (H.flow.eval (0:ℝ)∘(B k).X)=(B k).X:=by
      funext z
      change H.flow.eval 0 ((B k).X z)=(B k).X z
      exact H.flow.zero _
    simpa only [Eq] using result.2.2
  have actual:=c30rTod5_the_actual_positive_mixed_writer_reads_its_same_normalized_raw_metric_with_no_angular_or_radial_reselection
      H.g L κ ρ b dr rp.1 dr0 rad rb rd θ P₀ DP pd pz (B k).X V eq xx
  refine switch D Qe W P installed old terminal j p x q xs qs rp.1 kind gk root screen sign sign2 ?_
  intro ha hb hc
  have sk:P.kind (R.label j)=.nondegenerate:=kind
  have tu:P.timeUnits (R.label j)=1:=pt
  have dr':dr⁻¹=sign*P.gapUnits (R.label j):=drread
  have rot':DP (1,0)=P.producesIntrinsicCaps.drift j (1,y):=rot
  have sameFrame (a b c:ℝ)(A:a≠0)(B:b≠0)(C:c≠0)(m:Ω)
      (aa:a=ρ⁻¹)(bb:b=dr⁻¹)(cc:c=1)(mm:m=DP (1,0)):
      c30rTod5PhysicalCapTravelFrame L a b c A B C m=
        c30rTod5PhysicalCapTravelFrame L ρ⁻¹ dr⁻¹ 1 (inv_ne_zero rp.1.ne') (inv_ne_zero dr0) one_ne_zero (DP (1,0)):=by
    subst a b c m
    rfl
  let J₀:=c30rTod5PhysicalCapTravelFrame L _ _ _ ha hb hc (F.drift j (1,y))
  change dist ((actualChartJacobian J₀ (0:E)).transpose*source.G (.switch j p) 1 y*actualChartJacobian J₀ (0:E))
    (c30rTod5NormalizedMixedRindlerFourMatrix κ (γ q))<ε
  have mJ : J₀=c30rTod5PhysicalCapTravelFrame L ρ⁻¹ dr⁻¹ 1
      (inv_ne_zero rp.1.ne') (inv_ne_zero dr0) one_ne_zero (DP (1,0)):=
    sameFrame _ _ _ ha hb hc _ (by simp only [sk,tu,one_mul] <;> rfl) (by simpa only [sk] using dr'.symm)
      (by simp only [sk]) rot.symm
  rw [mJ,raw,actual]
  exact price

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_mixed_angle_room_and_its_actual_raw_writer_pay_uniform_timelikeness_of_the_installed_switch
