import C30RTod6TheSameActualRecedingCompactSharpSolutionsProduceTheirEntireOriginalUncutMovingMaterialFamilyAndTrueNormalsWithoutIndependentSpacetimeIsometriesOrNormalRegistrations
import C30RTod6OneActualPositiveSharpFillingHasOneCanonicalHeightOnItsEntireRetainedCorotatingAnnulusForAllRadiiAndNotSeparateLocalGraphChoices
import C30RTod6TheSameActualFiniteSpacetimeWriterAndOneUndeformedImmersionGenerateAnOpenLorentzAndSmoothParameterSpaceForEveryOriginalNormalizedPositiveZoom
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology Metric Matrix ContinuousLinearMap TopologicalSpace ClassificationInput WedgeEdge Tod3.SpinClifford Tod4 Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.Recovery
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel
local notation "Ω"=>(ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q"=>C30RBase H

/-- For an original finite end one undisturbed four-immersion and the true initial Ernst data suffice for the open real-parameter domain of the whole uncut exhaustion. Return the actual unique graph event at every truncated positive point and a *single* tail containing a whole compact for every admissible placement of that compact, rather than eventual membership separately at each point. The ambient physical time in the positive zoom is signed; no time orientation is imposed at the missing vertex. -/
theorem c30rTod6_the_actual_native_positive_exhaustion_has_one_open_canonical_Ernst_chamber_and_eventually_contains_each_true_compact_material_window_of_the_same_registered_maximal_solutions
 {T:ℕ→Type*}[∀n,TopologicalSpace (T n)][∀n,T2Space (T n)][∀n,ChartedSpace V (T n)][∀n,IsManifold CutModel ∞ (T n)]
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (A:∀n,ActualSpatialMetricAtlas (T n))(D:∀n,ActualFillingNativeADMAtlas (A n))(P:∀n,OpenPartialHomeomorph Q (T n))
 (s ν cuts:ℕ→ℝ)(sband:∀n,s n∈Icc (0:ℝ) 1)(recede:Tendsto cuts atTop atTop)(u:∀n,T n→ᵇℝ)
 (smooth:∀n p,ContDiffOn ℝ ∞ (u n∘((A n).chart p).symm) ((A n).chart p).target)
 (adm:∀n,(D n).pressureAdmissible (ν n) (u n))(zero:∀n,actualFillingCompactADMPhysicalResidual (A n) (D n) (ν n) (u n)=0)
 (Lor:∀n p y,y∈((A n).chart p).target→∃L:E≃L[ℝ]E,∀v w,chartB ((D n).metricAt (ν n) p) (actualAxisRepack.symm (0,y)) v w=graphMinkowskiPair (L v) (L w))
 {C:Type*}[TopologicalSpace C](e:OpenPartialHomeomorph Q (ℝ×C))(θ:OpenPartialHomeomorph C Ω)(act:StationaryFlow C)
 (X:E→M)(raw:Opens E)(g:Cov2)(v:E→E)(a b ψ:E→ℝ)
 (rg:∀z∈raw,g z=restMassActualNativeSpacetimeTensorPull X H.g z)(push:∀z∈raw,mfderiv STModel STModel X z (v z)=H.T (X z))
 (pot:∀z∈raw,a z=Qe.a (X z) ∧ b z=Qe.b (X z) ∧ ψ z=Qe.ψ (X z))(gs:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>g z i j) raw)
 (vS:ContDiffOn ℝ ∞ v raw)(aS:ContDiffOn ℝ ∞ a raw)(bS:ContDiffOn ℝ ∞ b raw)(ψS:ContDiffOn ℝ ∞ ψ raw)
 (fn:∀z∈raw,c30rOriginalF H (X z)<1)
 (μ η κ ε sig lo B:ℝ)(ep:0<ε)(y:Ω)(Z:Opens E):
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 let f:=fun z:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ η κ z
 let G:=fun t:ℝ=>c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe t) μ η κ ε y
 let U:=fun n:ℕ=>c30rTod6EntireOriginalMovingAnnulus θ y ε (cuts n) lo
 let π:=fun z:E=>(actualAxisRepack z).2
 let τ₀:=fun z:E=>(actualAxisRepack z).1
 let q:=fun x:V×ℝ=>e.symm (-Real.log (ε*x.1 0),act.eval (-x.2) (θ.symm (y+ε • (x.1 1,x.1 2))))
 MapsTo f Z raw→(∀z∈Z,IsUnit (G 1 z).det)→
 (∀z∈Z,MDifferentiableAt STModel STModel X (f z) ∧ (N.product (sig*τ₀ z,q (π z,τ₀ z))).val=X (f z))→
 (∀n p x,p∈(P n).source→x∈(P n).source→x∈(extChartAt CutModel p).source→let k:=extChartAt CutModel p
  P n x∈((A n).chart (P n p)).source ∧ (A n).chart (P n p) (P n x)=k x ∧ ∀t:ℝ,(D n).metricAt (ν n) (P n p) (actualAxisRepack.symm (t,k x))=c30rGSharpFromOriginal N Qe p (s n) (actualAxisRepack.symm (t,k x)))→
 (∀n,∀x∈U n,∀t:ℝ,q (x,t)∈(P n).source ∧ ContMDiffAt 𝓘(ℝ,V×ℝ) CutModel ∞ q (x,t))→
 (∀n,∃h:V→ℝ,ContDiffOn ℝ ∞ h (U n) ∧ ∀x∈U n,|h x|≤B ∧ (∀t:ℝ,sig*t=u n (P n (q (x,t))) ↔ t=h x))→
 ∃(h:ℕ→V→ℝ)(L:C30RTod6OriginalUncutPhysicalFillingGeometry G s h),
 ((Icc (0:ℝ) 1)×ˢ(Z:Set E)⊆L.space) ∧
 L.observer=(fun n=>stationaryGraphNormalCoord (G (s n)) (actualGraphVerticalPhysicalSlope (h n))∘actualGraphTiltedRepackImmersion (h n)) ∧
 (∀n,∀x∈U n,|h n x|≤B ∧ (∀t:ℝ,sig*t=u n (P n (q (x,t))) ↔ t=h n x)) ∧
 ∀K:Set V,IsCompact K→(∀x∈K,0<ε*x 0 ∧ ε*x 0<Real.exp (-lo) ∧ y+ε • (x 1,x 2)∈θ.target)→
 (∀x∈K,∀t:ℝ,|t|≤B→actualAxisRepack.symm (t,x)∈Z)→
 (∀x∈K,∀t:ℝ,|t|≤B→∀w∈Icc (0:ℝ) 1,G w (actualAxisRepack.symm (t,x)) 0 0<0)→
 ∀ᶠ n in atTop,K⊆L.uncut n:=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro f G U π τ₀ q maps base physical reg qp roots
 choose h hs live using roots
 obtain ⟨W,wIn,_,slot,geom⟩:=c30rTod6_each_original_undeformed_positive_end_immersion_produces_one_open_joint_smooth_and_Lorentz_normalized_four_metric_room_containing_both_physical_endpoints
    Qe X raw g v a b ψ rg push pot gs vS aS bS ψS fn μ η κ ε y Z maps base
 let j:=fun n:ℕ=>actualGraphTiltedRepackImmersion (h n)
 have tS:ContDiff ℝ ∞ (fun z:E=>sig*τ₀ z):=contDiff_const.mul (contDiff_fst.comp actualAxisRepack.contDiff)
 have hit(n:ℕ)(x:V)(hx:x∈U n):
     sig * τ₀ (j n x)=u n (P n (q (π (j n x),τ₀ (j n x)))):=by
   have rd:actualAxisRepack (j n x)=(h n x,x):=actualAxisRepack.apply_symm_apply _
   change sig*(actualAxisRepack (j n x)).1=u n (P n (q ((actualAxisRepack (j n x)).2,(actualAxisRepack (j n x)).1)))
   rw [rd]
   exact ((live n x hx).2 (h n x)).mpr rfl
 obtain ⟨L,sp,where_,obs⟩:=c30rTod6_the_actual_receding_native_compact_zeros_on_their_own_original_positive_material_windows_generate_the_full_geometric_family_on_their_true_event_domains_without_a_given_isometry_or_an_observer
    N Qe A D P s ν u smooth adm zero Lor X μ η κ ε ep y W Z U (fun z=>sig*τ₀ z) q h hs physical reg (fun _ _=>tS.contDiffAt) qp hit slot geom
 have covered:(Icc (0:ℝ) 1)×ˢ(Z:Set E)⊆L.space:=by rw [sp];exact wIn
 refine ⟨h,L,covered,obs,live,?_⟩
 intro K kc positive tube timelike
 by_cases ne:K.Nonempty
 · let rd:V→ℝ:=fun x=>ε*x 0
   have cont:Continuous rd:=continuous_const.mul ((EuclideanSpace.proj 0:V→L[ℝ]ℝ).continuous)
   obtain ⟨x₀,xin,lowest⟩:=kc.exists_isMinOn ne cont.continuousOn
   have floor:0<rd x₀:=(positive x₀ xin).1
   filter_upwards [recede.eventually_gt_atTop (-Real.log (rd x₀))] with n hn
   have behind:Real.exp (-(cuts n))<rd x₀:=(Real.lt_log_iff_exp_lt floor).mp (by linarith only [hn])
   intro x hx
   have hu:x∈U n:=⟨⟨behind.trans_le (lowest hx),(positive x hx).2.1⟩,(positive x hx).2.2⟩
   have hb:= (live n x hu).1
   have inside:j n x∈Z:=tube x hx (h n x) hb
   exact (where_ n x).mpr ⟨hu,inside,wIn ⟨sband n,inside⟩,timelike x hx (h n x) hb (s n) (sband n)⟩
 · have e0:K=∅:=Set.not_nonempty_iff_eq_empty.mp ne
   rw [e0]
   exact Filter.Eventually.of_forall (fun _=>empty_subset _)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_native_positive_exhaustion_has_one_open_canonical_Ernst_chamber_and_eventually_contains_each_true_compact_material_window_of_the_same_registered_maximal_solutions
