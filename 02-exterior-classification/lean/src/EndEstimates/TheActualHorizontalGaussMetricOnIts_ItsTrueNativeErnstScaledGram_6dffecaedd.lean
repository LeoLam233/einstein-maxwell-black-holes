import C30RTod6TheSameFinalGaussNormalReadsItsExactSquaredNativePressureAndTrueErnstWeightInTheActualMovingEndGraph
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open ClassificationInput Tod3.Recovery Tod3.C30RSeatFlux Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H
/-- The horizontal metric used by the final Gauss section, written on
its actual tilted graph.  The weight is the one recovered on section
tangents, not the spacetime lapse weight. -/
theorem c30rTod6_the_original_horizontal_Gram_on_the_same_final_tilted_section_is_its_native_zero_sharp_spatial_shear_times_the_true_Ernst_power
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (one:N.a=1)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (u:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1)
    (X:E→M)(q:V→Q)(w:V→ℝ)(U:Set V)(Uo:IsOpen U)(x:V)(xu:x∈U):
    letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    let σ:=fun p:Q=>N.product (u p,p)
    let κ:=fun p:Q=>(σ p).val
    let j:=actualGraphTiltedRepackImmersion w
    let z:=j x
    let G:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe 0)
    let p:V:=(actualGraphFullJetDisplay w x).2.2
    ContMDiff CutModel RModel ∞ u→(∀p,c30rZeroPhysicalGraphLaw N Qe p (c30rNativeHeight H u p))→
    ContDiffOn ℝ ∞ w U→ContMDiffAt NativeSpaceTimeModel STModel ∞ X z→
    (∀y∈U,X (j y)=κ (q y))→∀i k:Ix3,
      restMassActualNativeSpatialSectionPull (κ∘q) (knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ) x i k=
      (c30rGlobalL Qe 0 (X z))^(2/3:ℝ)*
        (G z i.succ k.succ+p i*G z 0 k.succ+p k*G z i.succ 0+p i*p k*G z 0 0):=by
  letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  intro σ κ j z G p us law ws xs event i k
  obtain ⟨ss,sec,unit,orth,positive,nread⟩:=c30rTod2_the_same_final_Gauss_normal_reads_the_exact_scaled_native_lapse_of_its_original_zero_graph N Qe one qa qb qψ u gap us law
  have place:X z=κ (q x):=event x xu
  have doc:X z∈H.outside:=place ▸ (σ (q x)).property
  have place' : X z = (σ (q x)).val := place
  have qs:=c30rTod5_the_same_literal_positive_old_graph_event_recovers_its_smooth_original_orbit_read_from_its_own_product_inverse
    N u X w q U Uo x xu ws xs event
  have eq:X∘j=ᶠ[𝓝 x]κ∘q:=(Uo.eventually_mem xu).mono event
  have dw: DifferentiableAt ℝ w x:=((ws.contDiffAt (Uo.mem_nhds xu)).differentiableAt (by simp))
  have dj:DifferentiableAt ℝ j x:=actualAxisRepack.symm.differentiableAt.comp x (dw.prodMk differentiableAt_id)
  have dm:HasMFDerivAt CutModel NativeSpaceTimeModel j x (fderiv ℝ j x):=dj.hasFDerivAt.hasMFDerivAt
  have ds:MDifferentiableAt CutModel STModel κ (q x):=((contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss).contMDiffAt.mdifferentiableAt (by simp)
  let J:=mfderiv NativeSpaceTimeModel STModel X z
  have joins:J.comp (fderiv ℝ j x)=(mfderiv CutModel STModel κ (q x)).comp (mfderiv CutModel CutModel q x):=
    (((xs.mdifferentiableAt (by simp)).hasMFDerivAt.comp x dm).congr_of_eventuallyEq eq.symm).mfderiv.symm.trans
       (ds.hasMFDerivAt.comp x (qs.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  let v:=fun i:Ix3=>mfderiv CutModel CutModel q x (endUnitAxis i)
  let V₀:=fun i:Ix3=>eAxis i.succ+p i • eAxis 0
  have cols(i:Ix3):J (V₀ i)=mfderiv CutModel STModel κ (q x) (v i):=by
    have fd:=congrArg (fun A:V→L[ℝ]E=>A (endUnitAxis i)) joins
    have av:fderiv ℝ j x (endUnitAxis i)=eAxis i.succ+p i • eAxis 0:=by
      rw [actualGraph_same_tilted_repack_immersion_true_differential w x (endUnitAxis i) dw]
      apply actualAxisRepack.injective
      rw [actualAxisRepack.apply_symm_apply,map_add,map_smul]
      apply Prod.ext
      · change fderiv ℝ w x (endUnitAxis i)=(eAxis i.succ) 0+p i*(eAxis 0) 0
        simp [eAxis,Fin.succ_ne_zero,Ne.symm]
        change (fderiv ℝ w x) (endUnitAxis i) = (fderiv ℝ w x) ((EuclideanSpace.basisFun Ix3 ℝ) i)
        rw [endUnitAxis_basis]
      · ext k
        change (endUnitAxis i) k=(eAxis i.succ) k.succ+p i*(eAxis 0) k.succ
        by_cases hk : i=k <;> simp [endUnitAxis,eAxis,hk,eq_comm]
    change J (fderiv ℝ j x (endUnitAxis i)) = mfderiv CutModel STModel κ (q x) (mfderiv CutModel CutModel q x (endUnitAxis i)) at fd
    rwa [av] at fd
  let g:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ
  let col:=fun i:Ix3=>mfderiv NativeSpaceModel STModel (κ∘q) x (endUnitAxis i)
  have cr(a:Ix3): col a=mfderiv CutModel STModel κ (q x) (v a):=by
    change mfderiv NativeSpaceModel STModel (κ∘q) x (endUnitAxis a)=_
    rw [mfderiv_comp x ds (qs.mdifferentiableAt (by simp))]
    rfl
  obtain ⟨_,scale,_,tan⟩:=
    the_actual_final_section_tangents_keep_the_same_canonical_zero_sharp_metric_times_its_exact_scale_recovered_from_any_true_regular_timelike_column
     H N Qe one qa qb qψ σ sec (q x) (H.timeDirection _) ss (gap _ (σ (q x)).property) (H.timelike_direction _)
  have atq:=tan (v i) (v k)
  rw [scale] at atq
  have pair (a b:E):chartB G z a b=c30rGlobalSharpTensor Qe 0 (X z) (J a) (J b):=
    c30rTod5_the_native_four_tensor_of_the_actual_physical_writer_pairs_every_original_tangent X (c30rGlobalSharpTensor Qe 0) z a b
  have expand:chartB G z (V₀ i) (V₀ k)=
    G z i.succ k.succ+p i*G z 0 k.succ+p k*G z i.succ 0+p i*p k*G z 0 0:=by
    dsimp only [V₀]
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    have slots(a b:Ix4):chartB G z (eAxis a) (eAxis b)=G z a b:=by
      simp [chartB_eval,eAxis]
    simp only [slots]
    ring
  have transfer:=congrArg
    (fun y:M=> (c30rGlobalL Qe 0 y)^(2/3:ℝ) *
      c30rGlobalSharpTensor Qe 0 y (J (V₀ i)) (J (V₀ k))) place'
  change g (κ (q x)) (col i) (col k)=_
  rw [cr,cr]
  calc
    _=(c30rGlobalL Qe 0 (κ (q x)))^(2/3:ℝ) * c30rGlobalSharpTensor Qe 0 (κ (q x)) (J (V₀ i)) (J (V₀ k)) := by
      rw [cols i,cols k]; exact atq
    _=(c30rGlobalL Qe 0 (X z))^(2/3:ℝ)* chartB G z (V₀ i) (V₀ k) := by rw [pair];exact transfer.symm
    _=_:=by rw [expand]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_original_horizontal_Gram_on_the_same_final_tilted_section_is_its_native_zero_sharp_spatial_shear_times_the_true_Ernst_power
