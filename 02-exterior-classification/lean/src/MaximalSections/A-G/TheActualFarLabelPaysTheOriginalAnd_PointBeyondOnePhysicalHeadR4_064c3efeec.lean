import C30RTod5TheWholeActualHarmonicFarEndUsesOneRadiusBeforeChoosingAnyReceivingAngleForItsTrueFlatSwitch
import C30RTod5EveryRetainedOriginalHarmonicOrbitBeyondOneFixedRadiusHasItsTrueUnrotatedPhysicalTimelikeVelocity
import C30RTod5TheTrueHarmonicOuterAngleCarriesItsLiteralRoundBilinearMetricAndTheExactlyOrthogonalCartesianRadialLegR4
import C30RTod5TheSameMatchedOriginalTimeInstallsExactlyItsChosenPhysicalEndFieldsInTheirOwnReceivingAnglesOnEveryLaterFillingR2
import C30RTod5TheActualGeneratedCapUsesItsOwnOneDimensionalAngularPhaseForRadialTravelR3

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace ContinuousLinearMap
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

universe u v
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S] {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type v}[Fintype (Option I)]{Y:I→Type u}[∀i,TopologicalSpace (Y i)]
local notation "Q" => (C30RBase H)
local notation "Idx" => Option I
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "Ω" => (ℝ×ℝ)
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "Iₙ" => 𝓘(ℝ,V)
local notation "Aw" => (Σ j:Idx,Ang j)

set_option maxHeartbeats 0 in
/-- One head in the original harmonic far orbit controls both pages
of every later cofinal filling, in every genuine receiving angle.
There is no bound on the travel time across the installed cap. -/
theorem c30rTod5_the_true_outer_log_head_supplies_its_actual_original_and_installed_unrotated_timelike_directions_in_all_receiving_angles
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (k:OpenPartialHomeomorph Q SpaceModel)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(B₀:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF B₀)(Bpos:0<B₀)
    (reader:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (src:letI:=H.actualOrbitChartedSpace;(B.log none).source=eAF.source)
    (angle:letI:=H.actualOrbitChartedSpace;∀q,(B.log none) q=((eAF q).1,ULift.up (eAF q).2)):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
    letI := B.ch
    letI:ChartedSpace V (Ang none):=B.ch none
    let F:Ang none≃ₜActualEndUnitSphere:=Homeomorph.ulift
    ContMDiff Iₙ (𝓡 2) ∞ F → ContMDiff (𝓡 2) Iₙ ∞ F.symm →
    ∃ R₀:ℝ,∀h, R₀<Real.exp h→
      (∀ q∈(B.log none).source,h≤(B.log none q).1 →
        let c:ℝ→M:=fun t=>(N.product (t,q)).val
        H.g (c 0) (velocity c 0) (velocity c 0)<0) ∧
      ∀ (c:Idx→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)(φ:Idx→ℝ→ℝ)
        (X:C30RTod5SamePhysicalCutRadius B.log c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
        (A:ActualFillingOriginalInteriorAndTerminalCharts
          (X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)) Q Aw Ω)
        (R:C30RTod5ActualSameTruncationShellRoster A L Idx){S₀:Set ℝ}
        (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₀)
        (P:C30RTod5OriginalAngularCapSeed R S₀),
        (∀ j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source)→
        (∀ j x,x∈(A.terminal j).source→((A.terminal j x).1.val,(A.terminal j x).2)=c30rTod5PhysicalRimChart B.log p B.angle j x.val)→
        (∀ j,W.model j=P.producesIntrinsicCaps.writtenModel j)→
        ∀g:ℝ,0<g→(∀s,p none s=g*(Real.exp (c none)-Real.exp s))→
        R.lo none=g*c30rTod5OriginalRatioScale true (c none)→
        R.hi none=g*(2*c30rTod5OriginalRatioScale true (c none))→
        R.label=Sigma.fst→
        P.kind none=.asymptoticallyFlat→P.timeUnits none=N.a→P.gapUnits none=g→
        P.scale none=c30rTod5OriginalRatioScale true (c none)→
        (∀ (j:Ang none) (β:Ω),
          let dθ:Ω→L[ℝ]V:=mfderiv I₂ Iₙ ((B.angle none j).symm:Ω→Ang none) β
          let γ:V→L[ℝ]V→L[ℝ]ℝ:=c30rTod5ActualOuterIntrinsicRoundGram
            (F:Ang none→ActualEndUnitSphere) ((B.angle none j).symm β)
          P.γ ⟨none,j⟩ (1,β)=γ.bilinearComp dθ dθ)→
        (∀ (j:Ang none) β,P.Y ⟨none,j⟩ (1,β)=0 ∧ P.W ⟨none,j⟩ (1,β)=0)→
        ∀ (old:Bool×Q)(terminal:Aw)(u:Bool×Q)(j:Ang none)
          (x:ActualFillingDouble (X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q))),
        let C:=A.closedWrittenDoubleCover.repackNative L
        let y:=C.chart (.inr ⟨none,j⟩) x
        let U:=actualAxisRepack.symm (1,L (0,-P.producesIntrinsicCaps.drift ⟨none,j⟩ (1,y)))
        x∈R.physicalRoom (.switch ⟨none,j⟩ u) →
        R.lo none≤X.radius x.val.2.val→X.radius x.val.2.val≤R.hi none→
        h≤(B.log none x.val.2.val).1→
        actualFillingPair4 ((W.actualWholePhysicalFill old terminal).actualTensor 1 (.inr ⟨none,j⟩) y) U U<0:=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  letI:=B.ch
  letI:ChartedSpace V (Ang none):=B.ch none
  intro F fs fi
  obtain ⟨R₁,install⟩:=c30rTod5_one_original_harmonic_radius_suffices_for_every_genuine_receiving_angle_of_the_actual_outer_flat_switch
    N Qe k eAF B₀ AF Bpos reader B.log B.angle
  obtain ⟨R₂,retained⟩:=c30rTod5_every_late_actual_harmonic_original_orbit_is_timelike_in_its_literal_unrotated_clock_velocity N k eAF B₀ AF
  have sub:(B.log none).source⊆k.source:=by
    obtain ⟨r,rb,rp,rc,kt,es,ks,ki,c⟩:=AF
    rw [src,es]
    exact fun q hq=>hq.1
  have dep:∀q∈(B.log none).source,(B.log none q).1=Real.log ‖k q‖:=by
    intro q hq
    exact (congrArg Prod.fst (angle q)).trans (reader q (src ▸ hq)).1
  have mk:∀q,(B.log none q).1=(eAF q).1 ∧ F (B.log none q).2=(eAF q).2:=by
    intro q;rw [angle];exact ⟨rfl,rfl⟩
  refine ⟨max R₁ R₂,?_⟩
  intro h hr
  refine ⟨?_,?_⟩
  · intro q qs hd
    apply retained q (sub qs)
    have hp:0<‖k q‖:=by
      obtain ⟨r,rb,rp,rc,kt,es,ks,ki,c⟩:=AF
      have z:q∈{q|q∈k.source∧B₀<‖k q‖}:=es ▸ (src ▸ qs)
      exact Bpos.trans z.2
    have hd':Real.exp h≤‖k q‖:=(Real.exp_le_exp.mpr (hd.trans_eq (dep q qs))).trans_eq (Real.exp_log hp)
    exact ((le_max_right R₁ R₂).trans_lt hr).trans_le hd'
  intro c p φ X L A R S₀ W P dom rd models g gp shape lo hi lab kind time gap scale gram stat old terminal u j x C y U xs low high hd
  let a:Aw:=⟨none,j⟩
  let n:Ω→SpaceModel:=fun z=>(F ((B.angle none j).symm z)).val
  let β:Ω:=(L.symm y).2
  let b:ℝ:=(L.symm y).1
  let ε:=c30rTod5OriginalRatioScale true (c none)
  let r:=c30rTod5NativeSignedAffineRadius true ε g b
  have Xs:x∈(C.chart (.inr a)).source:=(W.physicalRoomBook old terminal).physicalFilling.atHome (.switch a u) xs
  have ys:y∈(C.chart (.inr a)).target:=(C.chart (.inr a)).map_source Xs
  obtain ⟨hr₀,_p,bt,_,er,_,_⟩:=
    c30rTod5_each_outer_terminal_chart_reads_its_inverse_at_the_actual_log_of_its_whole_signed_physical_radius B.log c p B.angle X L A dom rd a g gp shape y ys
  have idq:((C.chart (.inr a)).symm y).val.2.val=x.val.2.val:=congrArg (fun q=>q.val.2.val) ((C.chart (.inr a)).left_inv Xs)
  have readR:(B.log none x.val.2.val).1=Real.log r:=by
    have z:=congrArg Prod.fst er
    change ((B.log none ((C.chart (.inr a)).symm y).val.2.val)).1=Real.log r at z
    rwa [idq] at z
  have hr':R₁<r:=by
    have hh:Real.exp h≤r:=(Real.exp_le_exp.mpr (hd.trans_eq readR)).trans_eq (Real.exp_log hr₀)
    exact ((le_max_left R₁ R₂).trans_lt hr).trans_le hh
  have xyz:L.symm y=(x.val.1,(A.terminal a x.val.2).2):=by
    change L.symm (L (A.writtenDoubleChart (.inr a) x))=_
    rw [L.symm_apply_apply]
    rfl
  have ab:|b|=X.radius x.val.2.val:=by
    change |(L.symm y).1|=_
    rw [xyz]
    exact actualFillingDouble_abs_coordinate _ A.dnonneg x
  have l:g*ε≤|b|:=by rw [ab,←lo];exact low
  have u':|b|≤g*(2*ε):=by rw [ab,←hi];exact high
  have la:R.label a=none:=by rw [lab]
  have Rγ:=c30rTod5_the_native_round_outer_screen_is_smooth_strictly_positive_and_is_the_same_cartesian_radial_split
    F fs fi (B.angle none j) (B.angleSmooth none j) (B.angleInvSmooth none j)
  dsimp only at Rγ
  have bt':β∈(B.angle none j).target:=bt
  have dn:DifferentiableAt ℝ n β:=by
    have smooth:ContMDiffOn I₂ 𝓘(ℝ,SpaceModel) ∞ n (B.angle none j).target:=
      (contMDiff_coe_sphere.comp fs).comp_contMDiffOn (B.angleInvSmooth none j)
    exact ((contMDiffOn_iff_contDiffOn.mp smooth).contDiffAt ((B.angle none j).open_target.mem_nhds bt')).differentiableAt (by simp)
  obtain ⟨_,_,_,gramRead,polar⟩:=Rγ.2 β bt'
  have pol:∀v w:ℝ×Ω,
      let E:=fderiv ℝ (fun z:ℝ×Ω=>z.1 • n z.2) (r,β)
      inner ℝ (E v) (E w)=v.1*w.1+r^2*P.γ a (1,β) v.2 w.2:=by
    intro v w E
    have γval := DFunLike.congr_fun (DFunLike.congr_fun (gram j β) v.2) w.2
    have value := γval.trans (gramRead v.2 w.2)
    exact (polar r v w).trans (congrArg (fun a:ℝ=>v.1*w.1+r^2*a) value.symm)
  have ha:P.kind (R.label a)=.asymptoticallyFlat:=by rw [la];exact kind
  have sa:P.timeUnits (R.label a)=N.a:=by rw [la];exact time
  have ga:P.gapUnits (R.label a)=g:=by rw [la];exact gap
  have ea:P.scale (R.label a)=ε:=by rw [la];exact scale
  have neg:=install a F n src mk (fun _ _=>rfl) c p φ X L A R W P dom rd models g gp shape old terminal u x
    l u' hr' xs ha sa ga ea dn pol
  have cc:=P.the_generated_model_pays_its_exact_corotating_clock_and_two_radial_directions a 1 W.one y ys
    (0:Ω) 0 0 (by simpa only [zero_smul] using (stat j β).1) (by simpa only [zero_smul] using (stat j β).2)
  have Zd:P.producesIntrinsicCaps.drift a (1,y)=0:=by
    simpa only [smul_zero] using cc.1
  have Ue:U=eAxis 0:=by
    change actualAxisRepack.symm (1,L (0,-P.producesIntrinsicCaps.drift a (1,y)))=_
    rw [Zd,neg_zero,show ((0:ℝ),(0:Ω))=(0:ℝ×Ω) from rfl,map_zero]
    ext i
    obtain ⟨a,b⟩ := c30rLead14_actualAxisRepack_symm_reads_all_slots ((1:ℝ),(0:SpaceModel))
    cases i using Fin.cases with
    | zero => rw [a]; rfl
    | succ i => rw [b]; rfl
  rw [Ue];exact neg
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_outer_log_head_supplies_its_actual_original_and_installed_unrotated_timelike_directions_in_all_receiving_angles
