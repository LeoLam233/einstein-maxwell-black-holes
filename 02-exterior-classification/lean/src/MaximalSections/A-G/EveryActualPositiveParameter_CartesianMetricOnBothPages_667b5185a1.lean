import C30RTod5TheSamePureOuterCapAtEveryPhysicalParameterIsTheActualCanonicalCartesianMetricThroughoutItsOwnUnroundedBuffer
import C30RTod5TheActualCanonicalCartesianOuterModelHasOnePhysicalNegativeTimeMarginOnEveryClosedPositiveBand
import C30RTod5TheChosenPhysicalAFSwitchOwnsOneExactInstalledCartesianTensorAndTheSameSmoothHarmonicCoordinateOnItsEntireReceivingRoom
import C30RTod5TheSamePureOuterCapIsExactlyCartesianFlatThroughoutTheRemainingUnroundedPhysicalBufferOnEitherActualPageR3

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
/-- The very same pure outer cap has the exact Cartesian flat
tensor and the actual harmonic Cartesian inverse on the entire
nonrounded buffer strictly beyond the active switch. -/
theorem c30rTod5_the_actual_pure_outer_buffer_and_the_same_harmonic_inverse_read_the_exact_canonical_cartesian_tensor_at_every_positive_parameter
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(unit:N.a=1)
    (k:OpenPartialHomeomorph Q SpaceModel)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(B:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF B)(Bpos:0<B)
    (reader:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)
 :
    ∀ (j:Σ i,J i)(mark:Y j.1→ActualEndUnitSphere)(n:Ω→SpaceModel)
    (src:(e j.1).source=eAF.source)(angs:∀q,((e j.1) q).1=(eAF q).1 ∧ mark ((e j.1) q).2=(eAF q).2)
    (marked:∀β∈(θ j.1 j.2).target,n β=(mark ((θ j.1 j.2).symm β)).val),
    ∀(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)(φ:I→ℝ→ℝ)
      (X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σi,J i) Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L I){S₀:Set ℝ}
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₀)
      (P:C30RTod5OriginalAngularCapSeed R S₀)(s:ℝ)(hs:s∈S₀),
      (∀l,(A.terminal l).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ l).source)→
      (∀l x,x∈(A.terminal l).source→((A.terminal l x).1.val,(A.terminal l x).2)=c30rTod5PhysicalRimChart e p θ l x.val)→
      (∀l,W.model l=P.producesIntrinsicCaps.writtenModel l)→
      ∀(g:ℝ),0<g→(∀x,p j.1 x=g*(Real.exp (c j.1)-Real.exp x))→
      ∀(old:Bool×Q)(terminal:Σi,J i)
        (x:ActualFillingDouble (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q))),
      let C:=A.closedWrittenDoubleCover.repackNative L
      let F:=(W.physicalRoomBook old terminal).physicalFilling
      let y:=(C.chart (.inr j)) x
      let ε:=c30rTod5OriginalRatioScale true (c j.1)
      let b:=(L.symm y).1
      let β:=(L.symm y).2
      let i:=R.label j
      let r:=c30rTod5NativeSignedAffineRadius true ε g b
      (b ≠ 0) → (r ≤ 9*ε/4) → x∈F.room (.cap j) →
      P.kind i=.asymptoticallyFlat→P.timeUnits i=N.a→P.gapUnits i=g→P.scale i=ε→
      DifferentiableAt ℝ n β→
      (∀a d:ℝ×Ω,
        let E:=fderiv ℝ (fun w:ℝ×Ω=>w.1 • n w.2) (r,β)
        inner ℝ (E a) (E d)=a.1*d.1+r^2*P.γ j (s,β) a.2 d.2)→
      let f:=fun q:SpaceModel=>c30rTod5NativeSignedAffineRadius true ε g (L.symm q).1 • n (L.symm q).2
      let E:=actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ f y))
      let M₀:=c30rTod5CanonicalUnitOuterCartesianModel s
      DifferentiableAt ℝ f y ∧
      (∀w∈(C.chart (.inr j)).target,
        k ((C.chart (.inr j)).symm w).val.2.val=f w ∧
        ((C.chart (.inr j)).symm w).val.2.val∈k.source ∧
        ‖f w‖=c30rTod5NativeSignedAffineRadius true ε g (L.symm w).1) ∧
      (W.actualWholePhysicalFill old terminal).actualTensor s (.inr j) y=E.transpose*M₀*E:=by
  obtain ⟨r₀,rb,rp,rc,kt,eSrc,ks,ki,cut⟩:=AF
  intro j mark n src angs marked c p φ X L A R S₀ W P s hs dom read install g gp shape old terminal x C F y ε b β i r nz big xs kind time gap scale dn polar f E M₀
  have ep:0<ε:=by change 0<Real.exp (c j.1)/3;positivity
  let rad:=c30rTod5NativeSignedAffineRadius true ε g
  let P₀:=f
  let l:C30RTod5SignedFillIndex H (Σj:I,J j):=.inr j
  have exactRead (w:SpaceModel)(S:w∈(C.chart l).target):
      let q:=((C.chart l).symm w).val.2.val
      k q=P₀ w ∧ q∈k.source ∧ ‖P₀ w‖=rad (L.symm w).1:=by
    intro q
    obtain ⟨rp,ps,θT,qs,qe,inv,_⟩:=
      c30rTod5_each_outer_terminal_chart_reads_its_inverse_at_the_actual_log_of_its_whole_signed_physical_radius
        e c p θ X L A dom read j g gp shape w S
    have es:q∈eAF.source:=src ▸ qs
    have info:q∈k.source ∧ B<‖k q‖:=by
      have hz:q∈{q | q∈k.source ∧ B<‖k q‖}:=by rw [←eSrc];exact es
      exact hz
    have nn:0<‖k q‖:=Bpos.trans info.2
    obtain ⟨dread,aread⟩:=reader q es
    obtain ⟨first,second⟩:=angs q
    change (e j.1) q=(Real.log (rad (L.symm w).1),(θ j.1 j.2).symm (L.symm w).2) at qe
    rw [qe] at first second
    dsimp only at first second
    have rp₀:0<rad (L.symm w).1:=rp
    have radialLog:Real.log ‖k q‖=Real.log (rad (L.symm w).1):=
      dread.symm.trans first.symm
    have eq:‖k q‖=rad (L.symm w).1:=by
      calc
        _=Real.exp (Real.log ‖k q‖):=(Real.exp_log nn).symm
        _=Real.exp (Real.log (rad (L.symm w).1)):=congrArg Real.exp radialLog
        _=_:=Real.exp_log rp₀
    have sy:n (L.symm w).2=‖k q‖⁻¹ • k q:=by
      rw [marked _ θT,second,aread]
    have E₀:P₀ w=k q:=by
      change rad (L.symm w).1 • n (L.symm w).2=_
      rw [←eq,sy,smul_smul,mul_inv_cancel₀ nn.ne',one_smul]
    exact ⟨E₀.symm,info.1,E₀ ▸ eq⟩

  obtain ⟨df,cap⟩:=
    c30rTod5_the_same_pure_outer_cap_is_the_canonical_cartesian_matrix_at_every_true_unrounded_buffer_point_on_both_pages
      P j s y n (P.γ j (s,β)) 1 g ε gp ep nz big kind (time.trans unit) gap scale rfl dn polar
  have raw:(W.actualWholePhysicalFill old terminal).actualTensor s (.inr j) y=W.model j s y:=
    F.actual_physical_filling_reads_its_written_home s hs (.cap j) x xs
  refine ⟨df,exactRead,?_⟩
  rw [raw,install]
  have J:c30rTod5TrueSignedPolarSpatialJacobian f y=actualSpatialTransferMatrix (fderiv ℝ f y):=by
    ext i j
    rw [actual_spatial_transfer_axis]
    rfl
  change P.producesIntrinsicCaps.writtenModel j s y=
    (actualFillingStationaryBlock (c30rTod5TrueSignedPolarSpatialJacobian f y)).transpose*M₀*
      actualFillingStationaryBlock (c30rTod5TrueSignedPolarSpatialJacobian f y) at cap
  rwa [J] at cap

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_pure_outer_buffer_and_the_same_harmonic_inverse_read_the_exact_canonical_cartesian_tensor_at_every_positive_parameter
