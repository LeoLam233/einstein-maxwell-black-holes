import C30RTod5EveryPhysicalOuterSignedPolarRoomRetainsTheEntireLiteralSmoothHarmonicCartesianSpatialTransition
import C30RTod5TheRealInstalledOuterSwitchPaysItsWholeCartesianFourTensorInItsIdenticalUnroundedHarmonicSignedPolarChart
import C30RTod5TheActualOuterSwitchReadsItsOwnRawOriginalMetricThroughThePreciselySameHarmonicSignedPolarChartR7
import C30RTod5TheInstalledFlatOuterSwitchUsesItsLiteralCartesianClockDirectionThroughItsOwnActualSignedPolarFrameR3
import C30RTod5TheOneInstalledOuterFlatCapHasTheExactHarmonicCartesianGramInTheUnroundedPolarSwitchOfEitherPageR4

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
variable {M U I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U][ChartedSpace SpaceModel U][IsManifold STModel ∞ M][IsManifold CutModel ∞ U][Fintype I]
  {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}
local notation "Q" => (C30RBase H)
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]{J:I→Type*}

set_option maxHeartbeats 0 in
/-- On both true pages the actual cutoff is timelike in its
unrotated time direction once the physical harmonic radius is
far enough. The raw endpoint, flat model and signed radial Jacobian
are those of the very same physical filling. -/
theorem c30rTod5_one_late_original_harmonic_scale_pays_the_actual_installed_cartesian_tensor_and_full_spatial_germ_through_its_true_signed_outer_switch
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (k:OpenPartialHomeomorph Q SpaceModel)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(B:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF B)(Bpos:0<B)
    (reader:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)
    : ∃ R₁:ℝ,∀ (j:Σ i,J i)(mark:Y j.1→ActualEndUnitSphere)(n:Ω→SpaceModel)
    (src:(e j.1).source=eAF.source)(angs:∀q,((e j.1) q).1=(eAF q).1 ∧ mark ((e j.1) q).2=(eAF q).2)
    (marked:∀β∈(θ j.1 j.2).target,n β=(mark ((θ j.1 j.2).symm β)).val),
    ∀(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)(φ:I→ℝ→ℝ)
      (X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σi,J i) Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L I){S₀:Set ℝ}
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₀)
      (P:C30RTod5OriginalAngularCapSeed R S₀),
      (∀l,(A.terminal l).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ l).source)→
      (∀l x,x∈(A.terminal l).source→((A.terminal l x).1.val,(A.terminal l x).2)=c30rTod5PhysicalRimChart e p θ l x.val)→
      (∀l,W.model l=P.producesIntrinsicCaps.writtenModel l)→
      ∀(g:ℝ),0<g→(∀x,p j.1 x=g*(Real.exp (c j.1)-Real.exp x))→
      ∀(old:Bool×Q)(terminal:Σi,J i)(u:Bool×Q)
        (x:ActualFillingDouble (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q))),
      let C:=A.closedWrittenDoubleCover.repackNative L
      let F:=(W.physicalRoomBook old terminal).physicalFilling
      let y:=(C.chart (.inr j)) x
      let ε:=c30rTod5OriginalRatioScale true (c j.1)
      let b:=(L.symm y).1
      let β:=(L.symm y).2
      let i:=R.label j
      let r:=c30rTod5NativeSignedAffineRadius true ε g b
      g*ε≤|b|→|b|≤g*(2*ε)→R₁<r→x∈F.room (.switch j u)→
      P.kind i=.asymptoticallyFlat→P.timeUnits i=N.a→P.gapUnits i=g→P.scale i=ε→
      DifferentiableAt ℝ n β→
      (∀a d:ℝ×Ω,
        let E:=fderiv ℝ (fun w:ℝ×Ω=>w.1 • n w.2) (r,β)
        inner ℝ (E a) (E d)=a.1*d.1+r^2*P.γ j (1,β) a.2 d.2)→
      let f:=fun q:SpaceModel=>c30rTod5NativeSignedAffineRadius true ε g (L.symm q).1 • n (L.symm q).2
      let J₀:=c30rTod5TrueSignedPolarSpatialJacobian f y
      let E:=actualFillingStationaryBlock J₀
      let V:=fun z:SpaceTimeModel=>(restMassActualProductChartRead N.product k 1 z).val
      let G₀:=restMassActualNativeSpacetimeTensorPull V H.g (restTimeWrittenSlice 0 (f y))
      let M₀:=c30rTod5ActualTimeSpatialBlock (-N.a^2) (1:Matrix Ix3 Ix3 ℝ)
      DifferentiableAt ℝ f y ∧
      (∀w∈(C.chart (.inr j)).target,
        k ((C.chart (.inr j)).symm w).val.2.val=f w ∧
        ((C.chart (.inr j)).symm w).val.2.val∈k.source) ∧
      f y∈k.target ∧ ‖f y‖=r ∧ (F.cut (.switch j u) y)∈Icc (0:ℝ) 1 ∧ IsUnit E.det ∧
      (W.actualWholePhysicalFill old terminal).actualTensor 1 (.inr j) y=
        E.transpose*c30rTod5GenuineNativeTemporalCutoff G₀ M₀ (F.cut (.switch j u) y)*E:=by
  obtain ⟨r₀,rb,rp,rc,kt,eSrc,ks,ki,cut⟩:=AF
  obtain ⟨R₁,Rp,price⟩:=
    c30rTod5_the_one_true_harmonic_outer_annulus_has_its_own_unrotated_timelike_filling_direction
      N r₀ rc rp k kt cut ki
  refine ⟨R₁,?_⟩
  intro j mark n src angs marked c p φ X L A R S₀ W P dom read install g gp shape old terminal u x C F y ε b β i r lo hi late xs kind time gap scale dn polar f J₀ E V G₀ M₀
  have ep:0<ε:=by change 0<Real.exp (c j.1)/3;positivity
  obtain ⟨df,cap⟩:=
    c30rTod5_the_true_installed_outer_cap_is_the_cartesian_flat_metric_through_its_very_same_unrounded_signed_polar_map
      P j y n (P.γ j (1,β)) N.a g ε gp ep lo hi kind time gap scale rfl dn polar
  have zs:x∈(C.chart (.inr j)).source:=F.atHome (.switch j u) xs
  have zo:x∈(C.chart (.inl u)).source:=(R.physicalRoom_old old (.switch j u) (by trivial)) xs
  obtain ⟨ft,norm,rechart,raw⟩:=
    c30rTod5_the_genuine_outer_switch_raw_tensor_uses_exactly_its_own_harmonic_cartesian_point_and_its_true_signed_polar_jacobian_with_the_full_original_cartesian_rechart
      N Qe k eAF B ⟨r₀,rb,rp,rc,kt,eSrc,ks,ki,cut⟩ Bpos reader e c p θ X L A j mark n src angs marked
      g gp shape dom read W.native u x zs zo df
  have hg:R₁<‖f y‖:=norm.symm ▸ late
  let a:C30RTod5ActualFillRoomIndex Q (Σi,J i):=.switch j u
  have sw:F.kind a=.switch (R.label j):=rfl
  have hc:F.cut a y∈Icc (0:ℝ) 1:=F.cutBounds a (R.label j) sw x xs
  have cap':F.M a 1 y=E.transpose*c30rTod5ActualTimeSpatialBlock (-N.a^2) (1:Matrix Ix3 Ix3 ℝ)*E:=
    (congrFun (congrFun (install j) 1) y).trans cap
  obtain ⟨gd,gt,neg⟩:=price (f y) hg 0 (F.cut a y) hc
  obtain ⟨U,physical⟩:=
    c30rTod5_the_real_installed_outer_switch_pays_its_whole_cartesian_four_tensor_in_the_identical_signed_polar_chart
      F N.a N.a0 a (R.label j) sw x G₀ J₀ gd gt xs raw cap'
  exact ⟨df,rechart,ft,norm,hc,U,physical⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_late_original_harmonic_scale_pays_the_actual_installed_cartesian_tensor_and_full_spatial_germ_through_its_true_signed_outer_switch
