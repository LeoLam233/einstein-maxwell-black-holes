import C30RTod5TheExactActualNativeRetainedChartAndItsOwnHarmonicStationaryReaderHaveOneWholePhysicalMetricGermR5
import C30RTod5TheOriginalTrueUnequalClockHarmonicLogarithmicNormalizationHasBothGenuineMetricGermsAndExactSpatialInverseR3
import C30RTod5TheTwoTruePhysicalRechartsComposeTheirExactWrittenMetricGermsBeforeTheActualGraphIsMoved

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap TopologicalSpace
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford C30RSeatEnds
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

set_option maxHeartbeats 0 in
/-- Every actual kept harmonic graph is the same graph in the logarithmic
receiver, with its true time rescaled. Neither its spatial regraph nor the
complete metric germ requires another slice or another clock. -/
theorem c30rTod5_the_same_actual_retained_native_graph_meets_its_true_logarithmic_room_in_one_exact_smooth_regraph
    {M S D:Type*}[TopologicalSpace M][TopologicalSpace S][TopologicalSpace D]
    [ChartedSpace E M][ChartedSpace V S][ChartedSpace V D]
    [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][IsManifold CutModel ∞ D]
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualSpatialMetricAtlas D)(T:C30RTod5ActualSameFillingSharpFamily A)
    (P:OpenPartialHomeomorph (C30RBase H) D)(k:OpenPartialHomeomorph (C30RBase H) V)
    (u:D→ᵇℝ)(s:ℝ)(q:V)(ε ν ℓ:ℝ)(εp:0<ε)(νp:0<ν)
    (x:V)(xp:0<x 0):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let F₀:=c30rTod5TrueAffineHarmonicLogRoom q ε ν
    let X:=fun y:V=>(actualAxisRepack (F₀ (actualAxisRepack.symm (0,y)))).2
    let p:=k.symm (X x)
    let a:=A.chart (P p)
    let e:=extChartAt CutModel p
    let R:=fun y:V=>e (k.symm (X y))
    let h:=fun y:V=>u (P (k.symm (X y)))/(ε*ν)
    let h₀:=u∘a.symm
    let j:=actualGraphTiltedRepackImmersion h
    let j₀:=actualGraphTiltedRepackImmersion h₀
    let B:=fun z:E=>(restMassActualProductChartRead N.product k 1 z).val
    let K:=fun y:V=>restMassActualNativeSpacetimeTensorPull B (c30rGlobalSharpTensor Qe s) (restTimeWrittenSlice 0 y)
    let a₁:=fun i=>ℓ*c30rTod5CartesianClockMultiplier ν i
    let G:=c30rTod5HarmonicLogWrittenMetric (fun (y:V) (i j:Ix4)=>a₁ i*a₁ j*K (q+ε • y) i j)
    X x∈k.target→p∈P.source→
    (∀r∈P.source,r∈e.source→P r∈a.source ∧ a (P r)=e r ∧ ∀t:ℝ,
       (T.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,e r))=
         c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,e r)))→
    ContMDiffOn CutModel CutModel ∞ k k.source →
    ContMDiffOn CutModel CutModel ∞ k.symm k.target →
    ContDiffOn ℝ ∞ h₀ a.target →
    ∃(W:Opens V)(F:E→E),(W:Set V)⊆a.target ∧ R x∈W ∧
      ContDiffAt ℝ ∞ R x ∧ ContDiffAt ℝ ∞ h x ∧
      WrittenIsometryAt (fun z=>(ℓ/ε)^2 • (T.nativeSharp s).metricAt 0 (P p) z) G F (j₀ (R x)) ∧
      j=ᶠ[𝓝 x](F∘(j₀∘R)):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro F₀ X p a e R h h₀ j j₀ B K a₁ G xx pp kept ks ki hs
  let O:=P.target∩P.symm⁻¹'(e.source∩k.source)
  have Oopen:IsOpen O:=P.continuousOn_symm.isOpen_inter_preimage P.open_target
    ((isOpen_extChartAt_source p).inter k.open_source)
  let W:Opens V:=⟨a.target∩a.symm⁻¹'O,
    a.continuousOn_symm.isOpen_inter_preimage a.open_target Oopen⟩
  let read:=fun y:V=>P.symm (a.symm y)
  have good(y:V)(Y:y∈W):y∈a.target ∧ a.symm y∈P.target ∧ read y∈e.source ∧ read y∈k.source :=Y
  have eq(y:V)(Y:y∈W):read y=e.symm y:=by
    obtain ⟨ya,yp,ye,_⟩:=good y Y
    have pr:P (read y)=a.symm y:=P.right_inv yp
    have r:read y∈P.source:=P.map_target yp
    have out:a (P (read y))=e (read y):=(kept _ r ye).2.1
    rw [pr,a.right_inv ya] at out
    exact (e.left_inv ye).symm.trans (congrArg e.symm out.symm)
  have wt:(W:Set V)⊆e.target:=by
    intro y Y
    obtain ⟨ya,yp,ye,_⟩:=good y Y
    have t:e (read y)=y:=by
      rw [←(kept _ (P.map_target yp) ye).2.1]
      change a (P (P.symm (a.symm y)))=y
      rw [P.right_inv yp,a.right_inv ya]
    exact t ▸ e.map_source ye
  have readS:ContMDiffOn CutModel CutModel ∞ read W:=
    ((contMDiffOn_extChartAt_symm (I:=CutModel) (n:=∞) p).mono wt).congr eq
  let F₁:=c30rTod5StationaryLiftOfOriginalSpatialChange (k∘read)
  let I:=c30rTod5TrueAffineHarmonicLogRoomInverse q ε ν
  let G₁:Cov2:=fun z=>(ℓ/ε)^2 • (T.nativeSharp s).metricAt 0 (P p) z
  let G₂:Cov2:=fun z=>(ℓ/ε)^2 • K (actualAxisRepack z).2
  have metric:= (c30rTod5_the_same_actual_retained_native_room_reaches_its_literal_harmonic_field_by_one_true_stationary_isometry_in_any_common_metric_units
    N Qe A T P k p s ((ℓ/ε)^2) (W:Set V) W.isOpen good
    (fun r rp re=>(kept r rp re).2) ks ki readS).2
  let z₀:=actualAxisRepack.symm ((0:ℝ),x)
  have xz:0<axisRead 1 z₀:=xp
  have Xs:ContDiffAt ℝ ∞ X x:=by
    have t:ContDiffAt ℝ ∞ F₀ z₀:=
      (c30rTod5_the_actual_affine_harmonic_log_room_keeps_its_own_time_space_and_every_written_differential_column q ε ν z₀ xz).2.1
    have ψ:ContDiff ℝ ∞ (fun y:V=>actualAxisRepack.symm ((0:ℝ),y)):=
      actualAxisRepack.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
    let c:V→E:=fun y=>actualAxisRepack.symm (0,y)
    have cs:ContDiffAt ℝ ∞ c x:=ψ.contDiffAt
    have tt:ContDiffAt ℝ ∞ F₀ (c x):=t
    have yS:ContDiffAt ℝ ∞ (F₀ ∘ c) x:=tt.comp x cs
    change ContDiffAt ℝ ∞ ((Prod.snd ∘ actualAxisRepack) ∘ (fun y:V=>F₀ (actualAxisRepack.symm (0,y)))) x
    exact (contDiff_snd.comp actualAxisRepack.contDiff).contDiffAt.comp x yS
  have θs:ContMDiffAt CutModel CutModel ∞ (fun y:V=>k.symm (X y)) x:=
    (ki.contMDiffAt (k.open_target.mem_nhds xx)).comp x (contMDiffAt_iff_contDiffAt.mpr Xs)
  have θnear:∀ᶠ y in 𝓝 x,k.symm (X y)∈P.source ∧ k.symm (X y)∈e.source ∧ X y∈k.target:=by
    have tt:Tendsto (fun y:V=>k.symm (X y)) (𝓝 x) (𝓝 p):=θs.continuousAt
    have eopen:IsOpen e.source:=isOpen_extChartAt_source p
    filter_upwards [tt.eventually ((P.open_source.inter eopen).eventually_mem
      ⟨pp,mem_extChartAt_source p⟩),Xs.continuousAt.tendsto.eventually (k.open_target.eventually_mem xx)] with y Y Xy
    exact ⟨Y.1,Y.2,Xy⟩
  have ek(y:V)(pp':k.symm (X y)∈P.source)(pe:k.symm (X y)∈e.source)(Xy:X y∈k.target):
      R y∈W ∧ a.symm (R y)=P (k.symm (X y)) ∧ k (read (R y))=X y:=by
    let r:=k.symm (X y)
    obtain ⟨pa,ar,_⟩:=kept r pp' pe
    have rr:a (P r)=R y:=ar
    have inv:a.symm (R y)=P r:=(congrArg a.symm rr).symm.trans (a.left_inv pa)
    have pri:P.symm (a.symm (R y))=r:=inv ▸ P.left_inv pp'
    have tr:R y∈a.target:=rr ▸ a.map_source pa
    refine ⟨⟨tr,?_⟩,inv,?_⟩
    · change a.symm (R y)∈P.target ∧ P.symm (a.symm (R y))∈e.source∩k.source
      exact ⟨inv.symm ▸ P.map_source pp',pri.symm ▸ ⟨pe,k.map_target Xy⟩⟩
    · change k (P.symm (a.symm (R y)))=X y
      rw [pri,k.right_inv Xy]
  have pX:=ek x pp (mem_extChartAt_source p) xx
  have RS:ContDiffAt ℝ ∞ R x:=by
    have ec:ContMDiffAt CutModel CutModel ∞ e p:=
      contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using (mem_extChartAt_source (I:=CutModel) p))
    exact contMDiffAt_iff_contDiffAt.mp (ec.comp x θs)
  have hid:h=ᶠ[𝓝 x](fun y=>h₀ (R y)/(ε*ν)):=by
    filter_upwards [θnear] with y Y
    change u (P (k.symm (X y)))/(ε*ν)=u (a.symm (R y))/(ε*ν)
    rw [(ek y Y.1 Y.2.1 Y.2.2).2.1]
  have hS:ContDiffAt ℝ ∞ h x:=
    (((hs.contDiffAt (a.open_target.mem_nhds (good _ pX.1).1)).comp x RS).div_const _).congr_of_eventuallyEq hid
  have same: F₀∘j=ᶠ[𝓝 x]F₁∘(j₀∘R):=by
    filter_upwards [θnear,(isOpen_lt (continuous_const) (normActualEuclideanAxisProjection (0:Ix3)).continuous).eventually_mem xp] with y Y yp
    have RealY:0<y 0:=yp
    have a0:0<axisRead 1 (j y):=RealY
    have a00:0<axisRead 1 (actualAxisRepack.symm ((0:ℝ),y)):=RealY
    have yz:actualAxisRepack (F₀ (j y))=(ε*ν*h y,X y):=by
      have a:=(c30rTod5_the_actual_affine_harmonic_log_room_keeps_its_own_time_space_and_every_written_differential_column q ε ν (j y) a0).1
      have b:=(c30rTod5_the_actual_affine_harmonic_log_room_keeps_its_own_time_space_and_every_written_differential_column q ε ν
        (actualAxisRepack.symm ((0:ℝ),y)) a00).1
      change actualAxisRepack (F₀ (j y))=_
      rw [a,show X y=q+ε • c30rTod5HarmonicLogSpatialReceiver (actualAxisRepack.symm ((0:ℝ),y)) from congrArg Prod.snd b]
      apply Prod.ext rfl
      rfl
    apply actualAxisRepack.injective
    change actualAxisRepack (F₀ (j y))=actualAxisRepack (F₁ (j₀ (R y)))
    rw [yz]
    change (ε*ν*h y,X y)=actualAxisRepack (actualAxisRepack.symm (h₀ (R y),k (read (R y))))
    rw [actualAxisRepack.apply_symm_apply,(ek y Y.1 Y.2.1 Y.2.2).2.2]
    have tm:ε*ν*h y=h₀ (R y):=by
      change ε*ν*(u (P (k.symm (X y)))/(ε*ν))=u (a.symm (R y))
      rw [(ek y Y.1 Y.2.1 Y.2.2).2.1]
      field_simp [εp.ne',νp.ne']
    exact Prod.ext tm rfl
  have ij:WrittenIsometryAt G₁ G₂ F₁ (j₀ (R x)):=metric _ (by
    change (actualAxisRepack (actualAxisRepack.symm (h₀ (R x),R x))).2∈W
    rw [actualAxisRepack.apply_symm_apply]
    exact pX.1)
  have ji:WrittenIsometryAt G₂ G I (F₀ (j x)):=
    (c30rTod5_the_actual_affine_logarithmic_renormalization_is_a_true_metric_germ_in_both_directions K q ε ν ℓ εp νp (j x) xp).2
  have bz:F₀ (j x)=F₁ (j₀ (R x)):=same.self_of_nhds
  have ji':WrittenIsometryAt G₂ G I (F₁ (j₀ (R x))):=by rw [←bz];exact ji
  let F:=I∘F₁
  have same':j=ᶠ[𝓝 x](F∘(j₀∘R)):=by
    filter_upwards [same,(isOpen_lt continuous_const (normActualEuclideanAxisProjection (0:Ix3)).continuous).eventually_mem xp] with y Y yp
    have i: I (F₀ (j y))=j y:=
      (c30rTod5_the_true_compensated_cartesian_and_logarithmic_rooms_are_exact_smooth_local_inverses q ε ν εp.ne' νp.ne').2.2 (j y) yp
    exact i.symm.trans (congrArg I Y)
  exact ⟨W,F,fun y Y=>(good y Y).1,pX.1,RS,hS,
    c30rTod5_the_two_actual_written_isometries_compose_on_their_very_same_physical_spacetime_germ G₁ G₂ G F₁ I _ ij ji',same'⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_retained_native_graph_meets_its_true_logarithmic_room_in_one_exact_smooth_regraph
