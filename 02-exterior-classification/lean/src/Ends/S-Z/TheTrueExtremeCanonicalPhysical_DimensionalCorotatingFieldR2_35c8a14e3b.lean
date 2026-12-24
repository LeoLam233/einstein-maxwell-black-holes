import C30RSeatEndsTheOriginalExtremeBlackHoleEndHasItsLiteralRankOneDeformedMetricModelAndUniformErrorsInEveryNativeCorotatingJetOnAllTimesAndTheWholePhysicalErnstParameterIntervalR5
import C30RSeatEndsTheSameActuallyInstalledPhysicalDoubleReadsItsNonlinearCutoffAndFirstMetricJetInEveryTrueRescaledTransitionRoomR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ClassificationInput Tod4 WedgeEdge Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)
local notation "Key" => (Ix4×Ix4×Option Ix4)

private theorem matrixDerivativeSlot (f:Cov2)(z:E)(d:DifferentiableAt ℝ f z)(k i j:Ix4):
    (fderiv ℝ f z (eAxis k)) i j=chartPartial (fun w=>f w i j) z k:=by
  let h:Mat→L[ℝ]ℝ:=(show (Ix4→ℝ)→L[ℝ]ℝ from ContinuousLinearMap.proj j).comp
        (show Mat→L[ℝ](Ix4→ℝ) from ContinuousLinearMap.proj i)
  have eq:fderiv ℝ (h∘f) z=h.comp (fderiv ℝ f z):=(h.hasFDerivAt.comp z d.hasFDerivAt).fderiv
  exact (congrArg (fun u:E→L[ℝ]ℝ=>u (eAxis k)) eq).symm

variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C]

/-- Feed two actual written metric germs at the same event. No first-jet
comparison is supplied by the filling: all eighty numbers follow from the
already measured physical four-dimensional corotating writer. The compact
set is spatial only, so its estimate is valid for the entire real time axis. -/
theorem the_fixed_physical_extreme_end_supplies_both_true_metric_inputs_of_the_installed_switch_to_first_order_from_its_original_corotating_field_words
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)
 {j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)(Γ:C→ℝ)
 (horizon:C→ℝ×(ℝ×ℝ))(P:ℝ→C→C)(up:Bool)(Φ:C×ℝ→C)(i:C)(K:Set (ℝ×Ω))
 (δ:ℝ)(δp:0<δ):
 let π:E→L[ℝ]ℝ×Ω:=(axisRead 1).prod chargedGaussianAngleProjection
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ
 let raw:=fun (e s:ℝ)=>restMassActualNativeSpacetimeTensorPull (X e) (c30rGlobalSharpTensor Q s)
 let model:=fun s=>originalSharpExtremePhysicalLimit A Γ horizon P up i s
 (∀a b:Ix4,∀I:List Ix4,∃L≥0,∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,
     |gncActualOrdinaryWord I (fun y=>raw ε s y a b) z-gncActualOrdinaryWord I (fun y=>model s y a b) z|≤L*ε)→
 ∃V≥0,∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,∀ (G M:Cov2),
    G=ᶠ[𝓝 z]raw ε s→ M=ᶠ[𝓝 z]model s→DifferentiableAt ℝ G z→DifferentiableAt ℝ M z→
    ‖G z-M z‖≤V*ε ∧ ∀b:Ix4,‖fderiv ℝ G z (eAxis b)-fderiv ℝ M z (eAxis b)‖≤V*ε:=by
 classical
 intro π X raw model price
 let word:Option Ix4→List Ix4:=fun i=>i.elim [] (fun k=>[k])
 have paid(q:Key):=price q.1 q.2.1 (word q.2.2)
 choose B nn bound using paid
 let V:=∑q:Key,B q
 have v0:0≤V:=Finset.sum_nonneg (fun q _=>nn q)
 have level(q:Key):B q≤V:=Finset.single_le_sum (fun q _=>nn q) (Finset.mem_univ q)
 refine ⟨V,v0,?_⟩
 intro ε he s hs z hz G M g m dg dm
 have pos:0≤V*ε:=mul_nonneg v0 he.1.le
 have w(k l:Ix4)(t:Option Ix4): |gncActualOrdinaryWord (word t) (fun y=>raw ε s y k l) z-
      gncActualOrdinaryWord (word t) (fun y=>model s y k l) z|≤V*ε:=
    (bound (k,l,t) ε he s hs z hz).trans (mul_le_mul_of_nonneg_right (level _) he.1.le)
 have ge(k l:Ix4):(fun y=>G y k l)=ᶠ[𝓝 z](fun y=>raw ε s y k l):=g.mono (fun y h=>congrArg (fun a:Mat=>a k l) h)
 have me(k l:Ix4):(fun y=>M y k l)=ᶠ[𝓝 z](fun y=>model s y k l):=m.mono (fun y h=>congrArg (fun a:Mat=>a k l) h)
 constructor
 · apply (pi_norm_le_iff_of_nonneg pos).mpr;intro k;apply (pi_norm_le_iff_of_nonneg pos).mpr;intro l
   change |G z k l-M z k l|≤V*ε
   have gz:G z k l=raw ε s z k l:=(ge k l).self_of_nhds
   have mz:M z k l=model s z k l:=(me k l).self_of_nhds
   rw [gz,mz];exact w k l none
 · intro t;apply (pi_norm_le_iff_of_nonneg pos).mpr;intro k;apply (pi_norm_le_iff_of_nonneg pos).mpr;intro l
   change |(fderiv ℝ G z (eAxis t)) k l-(fderiv ℝ M z (eAxis t)) k l|≤V*ε
   rw [matrixDerivativeSlot G z dg t k l,matrixDerivativeSlot M z dm t k l]
   change |fderiv ℝ (fun y=>G y k l) z (eAxis t)-fderiv ℝ (fun y=>M y k l) z (eAxis t)|≤V*ε
   rw [(ge k l).fderiv_eq,(me k l).fderiv_eq];exact w k l (some t)

#print axioms the_fixed_physical_extreme_end_supplies_both_true_metric_inputs_of_the_installed_switch_to_first_order_from_its_original_corotating_field_words
end
end EMClassification.C30RSeatEnds
