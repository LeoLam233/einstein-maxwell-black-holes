import C30RTod5TheTruePositiveParameterClosedOuterSwitchIsExactlyTheWholeHarmonicCartesianNonlinearCutoffNotOnlyItsTimeSign
import C30RTod5EveryActualPositiveParameterUnroundedPureOuterBufferReadsItsOriginalHarmonicCoordinatesAndItsWholeCartesianMetricOnBothPages

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open C30RSeatEnds Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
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
theorem c30rTod5_one_original_radius_pays_the_full_installed_sharp_cartesian_switch_and_its_actual_spatial_inverse_on_both_pages
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (δ:ℝ)(dp:0<δ)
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
      (P:C30RTod5OriginalAngularCapSeed R S₀)(s:ℝ)(hs:s∈S₀)(band:s∈Icc δ 1),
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
        inner ℝ (E a) (E d)=a.1*d.1+r^2*P.γ j (s,β) a.2 d.2)→
      let f:=fun q:SpaceModel=>c30rTod5NativeSignedAffineRadius true ε g (L.symm q).1 • n (L.symm q).2
      let E:=actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ f y))
      DifferentiableAt ℝ f y ∧
      (∀w∈(C.chart (.inr j)).target,k ((C.chart (.inr j)).symm w).val.2.val=f w) ∧
      ((W.actualWholePhysicalFill old terminal).actualTensor s (.inr j) y=
        E.transpose * c30rTod5GenuineNativeTemporalCutoff
          (restMassActualNativeSpacetimeTensorPull (fun z:SpaceTimeModel=>(restMassActualProductChartRead N.product k 1 z).val)
            (c30rGlobalSharpTensor Qe s) (restTimeWrittenSlice 0 (f y)))
          (c30rTod5CanonicalUnitOuterCartesianModel s) (F.cut (.switch j u) y) * E):=by
  obtain ⟨R₁,_,price⟩:=
    c30rTod5_the_fixed_original_unit_harmonic_chart_pays_the_uniform_actual_positive_band_outer_cutoff_in_its_unchanged_cartesian_time
      N Qe unit qa qb qψ k eAF B AF δ dp
  refine ⟨R₁,?_⟩
  intro j mark n src angs marked c p φ X L A R S₀ W P s hs band dom read install g gp shape old terminal u x C F y ε b β i r lo hi late xs kind time gap scale dn polar
  have ep:0<ε:=by change 0<Real.exp (c j.1)/3;positivity
  let f:=fun q:SpaceModel=>c30rTod5NativeSignedAffineRadius true ε g (L.symm q).1 • n (L.symm q).2
  let J₀:=c30rTod5TrueSignedPolarSpatialJacobian f y
  let E:=actualFillingStationaryBlock J₀
  let V:=fun z:SpaceTimeModel=>(restMassActualProductChartRead N.product k 1 z).val
  let G₀:=restMassActualNativeSpacetimeTensorPull V (c30rGlobalSharpTensor Qe s) (restTimeWrittenSlice 0 (f y))
  let M₀:=c30rTod5CanonicalUnitOuterCartesianModel s
  obtain ⟨df,cap⟩:=
    c30rTod5_the_true_installed_outer_cap_at_every_parameter_is_the_same_canonical_cartesian_model_in_its_unrounded_polar_frame
      P j s y n (P.γ j (s,β)) 1 g ε gp ep lo hi kind (time.trans unit) gap scale rfl dn polar
  have zs:x∈(C.chart (.inr j)).source:=F.atHome (.switch j u) xs
  have zo:x∈(C.chart (.inl u)).source:=(R.physicalRoom_old u (.switch j u) (by trivial)) xs
  obtain ⟨ft,norm,raw⟩:=
    c30rTod5_the_actual_raw_outer_switch_at_each_parameter_is_the_same_true_canonical_cartesian_tensor_in_its_literal_signed_polar_change
      N Qe k eAF B AF Bpos reader e c p θ X L A j mark n src angs marked
      g gp shape dom read W.native u s x zs zo df
  have hg:R₁<‖f y‖:=norm.symm ▸ late
  let a:C30RTod5ActualFillRoomIndex Q (Σi,J i):=.switch j u
  have sw:F.kind a=.switch (R.label j):=rfl
  have hc:F.cut a y∈Icc (0:ℝ) 1:=F.cutBounds a (R.label j) sw x xs
  have cap':F.M a s y=E.transpose*M₀*E:=
    (congrFun (congrFun (install j) s) y).trans cap
  obtain ⟨gd,gt,neg⟩:=price (f y) hg s band (F.cut a y) hc
  have mo:=c30rTod5_the_actual_cartesian_cap_model_has_its_true_affine_time_and_complete_lorentz_sign_at_each_positive_parameter s (dp.trans_le band.1)
  have eq:=c30rTod5_the_actual_outer_blend_at_each_parameter_is_the_whole_nonlinear_cutoff_in_its_physical_signed_polar_differential
    F s hs a (R.label j) sw x G₀ M₀ J₀ gd gt (isUnit_iff_ne_zero.mpr (ne_of_lt mo.1)) mo.2.2.1 xs raw cap'
  have jEq:J₀=actualSpatialTransferMatrix (fderiv ℝ f y):=by
    ext i j
    rw [actual_spatial_transfer_axis]
    rfl
  rw [jEq] at eq
  refine ⟨df,?_,eq⟩
  intro w wS
  let rad:=c30rTod5NativeSignedAffineRadius true ε g
  let q:=((C.chart (.inr j)).symm w).val.2.val
  obtain ⟨rp,_,θT,qs,qe,_,_⟩:=
    c30rTod5_each_outer_terminal_chart_reads_its_inverse_at_the_actual_log_of_its_whole_signed_physical_radius
      e c p θ X L A dom read j g gp shape w wS
  have es:q∈eAF.source:=src ▸ qs
  obtain ⟨r₀,rb,rp₀,rc,kt,eSrc,ks,ki,cut⟩:=AF
  have info:q∈k.source ∧ B<‖k q‖:=by
    have h:q∈{q | q∈k.source ∧ B<‖k q‖}:=by rw [←eSrc];exact es
    exact h
  have nn:0<‖k q‖:=Bpos.trans info.2
  obtain ⟨dread,aread⟩:=reader q es
  obtain ⟨first,second⟩:=angs q
  change (e j.1) q=(Real.log (rad (L.symm w).1),(θ j.1 j.2).symm (L.symm w).2) at qe
  rw [qe] at first second
  dsimp only at first second
  have er:‖k q‖=rad (L.symm w).1:=
    (Real.exp_log nn).symm.trans ((congrArg Real.exp (dread.symm.trans first.symm)).trans (Real.exp_log rp))
  have sy:n (L.symm w).2=‖k q‖⁻¹ • k q:=by rw [marked _ θT,second,aread]
  change k q=rad (L.symm w).1 • n (L.symm w).2
  rw [←er,sy,smul_smul,mul_inv_cancel₀ nn.ne',one_smul]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_original_radius_pays_the_full_installed_sharp_cartesian_switch_and_its_actual_spatial_inverse_on_both_pages
