import C30RTod6TheActualBaseMetricLapseOfArbitrarilyTiltedRecedingFiniteGraphsConvergesToTheTrueLapseOfTheirSameRegularPhysicalLimit
import C30RTod6TheRealComparisonBaseLapseOfItsOwnNormalizedUnitNormalIsHolderSmallAtEveryTrueRegularFiniteCut
import C30RTod5OneFixedTrueSmallFiniteRadiusAndRecedingCutsShareTheSameUniformRimTolerance
import C30RTod6OneEntireActualFiniteRoomHasNonsingularPhysicalSharpMetricBeforeSpecifyingAnyRecedingGraphOrAnyLimitingSlope
import C30RTod6FourTrueHolderSlotsOnTheActualFiniteRimExtractOneMovingPositiveRadiusGraphEventAndItsOwnThreeNonstationarySlopeEntries

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology TopologicalSpace Matrix ClassificationInput Tod4 Tod3.SpinWeak Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform Tod3.Recovery
open scoped Topology BigOperators Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {H:ClassificationInput (M:=M) (S:=S)}
/-- A comparison measurement records its actual spacetime event and an actual
tangent vector there. Equality is equality of the physical data, not a given
equality between two unrelated limiting scalars. -/
structure C30RTod6OnePhysicalRimObservation (M:Type*)[TopologicalSpace M][ChartedSpace E M] where
 s:ℝ
 y:M
 n:TVec y

def c30rTod6OriginalRimObserverLapse (Q:ActualNormalizedErnstPotentials H)(u:C30RTod6OnePhysicalRimObservation M):ℝ:=
 -c30rGlobalBaseTensor Q u.s u.y u.n (H.T u.y)

def c30rTod6FlipTheSameRimObserver (u:C30RTod6OnePhysicalRimObservation M):C30RTod6OnePhysicalRimObservation M:=⟨u.s,u.y,-u.n⟩

private theorem tod6_same_rim_unsigned_observation_is_independent_of_the_two_normal_signs
 (Q:ActualNormalizedErnstPotentials H)(u:C30RTod6OnePhysicalRimObservation M):
 |c30rTod6OriginalRimObserverLapse Q (c30rTod6FlipTheSameRimObserver u)|=|c30rTod6OriginalRimObserverLapse Q u|:=by
 change |-c30rGlobalBaseTensor Q u.s u.y (-u.n) (H.T u.y)|=|-c30rGlobalBaseTensor Q u.s u.y u.n (H.T u.y)|
 simp

/-- The regular graph sample in genuine canonical units on the original
manifold. The same construction applies before and after the compact C¹
extraction, including when the angular component of its slope is nonzero. -/
def c30rTod6RimObserverWrittenByItsTrueFiniteGraph (Q:ActualNormalizedErnstPotentials H)(X:E→M)
 (μ ν s:ℝ)(z:E)(P:GraphSlopeField):C30RTod6OnePhysicalRimObservation M:=
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let y:=X (F z)
 let G:=c30rTod6FinitePhysicalRegularSharpFamily Q X μ ν s
 let J:E→L[ℝ]TVec y:=(mfderiv NativeSpaceTimeModel STModel X (F z)).comp F
 let n:=((c30rGlobalL Q s y)^(-(1/3):ℝ)) • (J (stationaryGraphNormalCoord G P z))
 ⟨s,y,n⟩

/-- The signed material chart and subsequence are chosen after the receding
sequence and angular sample. There is no separately assumed convergence
of normals, lapses, inverses or pressure. -/
structure C30RTod6ActualFiniteRimJetExtraction (Q:ActualNormalizedErnstPotentials H) where
 X:E→M
 μ:ℝ
 ν:ℝ
 k:ℝ
 g:ℝ→Cov2
 O:Set E
 velocity:E→Ω
 s:ℕ→ℝ
 s₀:ℝ
 z:ℕ→E
 z₀:E
 P:ℕ→GraphSlopeField
 P₀:GraphSlopeField
 sc:Tendsto s atTop (𝓝 s₀)
 zc:Tendsto z atTop (𝓝 z₀)
 vc:ContinuousAt velocity z₀
 jet:∀i,Tendsto (fun n=>P n (z n) i) atTop (𝓝 (P₀ z₀ i))
 os:IsOpen O
 hs:s₀∈Icc 0 1
 sn:∀ᶠ n in atTop,s n∈Icc 0 1
 smooth:∀u∈Icc (0:ℝ) 1,∀v∈O,∀i j:Ix4,ContDiffAt ℝ ∞ (fun p:ℝ×E=>g p.1 p.2 i j) (u,v)
 phys:∀u∈Icc (0:ℝ) 1,∀v∈O,0<v 0→0<v 1→g u v=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q u) v
 center:c30rTod6PhysicalNullRelabel μ ν z₀∈O
 armA:0<c30rTod6PhysicalNullRelabel μ ν z₀ 0
 armB:0<c30rTod6PhysicalNullRelabel μ ν z₀ 1
 xreg:ContinuousAt X (c30rTod6PhysicalNullRelabel μ ν z₀)
 exterior:X (c30rTod6PhysicalNullRelabel μ ν z₀)∈H.outside
 motion:let F:=c30rTod6PhysicalNullRelabel μ ν
   ∀z,F z∈O→0<F z 0→0<F z 1→mfderiv STModel STModel X (F z) (F (c30rTod6TrueRegularBoostField k (velocity z) z))=H.T (X (F z))
 good:∀u∈Icc (0:ℝ) 1,∀v∈O,0<v 0→0<v 1→0<c30rGlobalL Q u (X v)
 pressure:0<stationaryGraphPressure (c30rTod6FinitePhysicalRegularSharpFamily Q X μ ν s₀) P₀ z₀

def C30RTod6ActualFiniteRimJetExtraction.sample {Q:ActualNormalizedErnstPotentials H}(a:C30RTod6ActualFiniteRimJetExtraction Q)(j:ℕ):C30RTod6OnePhysicalRimObservation M:=
 c30rTod6RimObserverWrittenByItsTrueFiniteGraph Q a.X a.μ a.ν (a.s j) (a.z j) (a.P j)

def C30RTod6ActualFiniteRimJetExtraction.last {Q:ActualNormalizedErnstPotentials H}(a:C30RTod6ActualFiniteRimJetExtraction Q):C30RTod6OnePhysicalRimObservation M:=
 c30rTod6RimObserverWrittenByItsTrueFiniteGraph Q a.X a.μ a.ν a.s₀ a.z₀ a.P₀

/-- The compactness premise is paid by the actual moving maximal graphs,
not by an abstract sequence of potential normal observers. On a fixed
positive-radius compact cut the same four Holder slots deliver the source
graph, all its true slopes, and the real parameter. The positive pressure
of the *limit* is deduced from the measured common pressure of the actual
samples (#2118) and the receiving room's ambient nondegeneracy. -/
theorem c30rTod6_the_actual_finite_comparison_rim_constructs_its_moving_normal_extraction_from_four_holder_slots_a_real_material_window_and_the_observed_approximating_angle_margin
 {Q:ActualNormalizedErnstPotentials H}(X:E→M)(μ ν k:ℝ)(g:ℝ→Cov2)(O:Opens E)(v:E→Ω)
 (pole:E)(room:c30rTod6AWholeTrueFinitePositiveRoomHasOriginalNondegenerateRegularMetric Q X pole O)
 (μpos:0<μ)(νpos:0<ν)
 (δ α C:ℝ)(dlo:0≤δ)(ap:0<α)(cp:0≤C)
 (S K:Set SpaceModel)(Sc:IsCompact S)(Kc:IsCompact K)(KS:K⊆interior S)
 (U:TopologicalSpace.Opens SpaceModel)(SU:S⊆U)(s:ℕ→ℝ)(sp:∀n,s n∈Icc δ 1)
 (x:ℕ→SpaceModel)(xp:∀n,x n∈K)(u:ℕ→SpaceModel→ℝ)
 (us:∀n,ContDiffOn ℝ 1 (u n) U)
 (uh:∀n,ActualGraphLocalScalarHolderBound S α C (u n))
 (dh:∀n i,ActualGraphLocalScalarHolderBound S α C (chartDirectional (endUnitAxis i) (u n)))
 (Z:Set E)(closed:IsClosed Z)
 (starts:∀n,actualAxisRepack.symm (u n (x n),x n)∈Z)
 (smooth:∀t∈Icc (0:ℝ) 1,∀p∈O,∀i j:Ix4,ContDiffAt ℝ ∞ (fun l:ℝ×E=>g l.1 l.2 i j) (t,p))
 (phys:∀t∈Icc (0:ℝ) 1,∀p∈O,0<p 0→0<p 1→g t p=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q t) p)
 (good:∀t∈Icc (0:ℝ) 1,∀p∈O,0<p 0→0<p 1→0<c30rGlobalL Q t (X p))
 (margin:ℝ)(mp:0<margin):
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let G:=c30rTod6FinitePhysicalRegularSharpFamily Q X μ ν
 let z:=fun n=>actualAxisRepack.symm (u n (x n),x n)
 let V:=Classical.choose (room μ ν μpos νpos)
 Z⊆(V:Set E)→
 (∀p∈Z,F p∈O ∧ 0<F p 0 ∧ 0<F p 1 ∧ ContinuousAt v p ∧ ContinuousAt X (F p) ∧ X (F p)∈H.outside)→
 (∀p,F p∈O→0<F p 0→0<F p 1→mfderiv STModel STModel X (F p) (F (c30rTod6TrueRegularBoostField k (v p) p))=H.T (X (F p)))→
 (∀ᶠ n in atTop,margin≤stationaryGraphPressure (G (s n)) (actualGraphVerticalPhysicalSlope (u n)) (z n))→
 ∃(r:ℕ→ℕ)(a:C30RTod6ActualFiniteRimJetExtraction Q)(w:SpaceModel→ℝ)(x₀:SpaceModel),
 StrictMono r ∧ x₀∈K ∧ ContDiffOn ℝ 1 w (interior S) ∧
 a.X=X ∧ a.μ=μ ∧ a.ν=ν ∧ a.k=k ∧ a.velocity=v ∧
 a.s=(fun n=>s (r n)) ∧ a.s₀∈Icc δ 1 ∧ a.z=(fun n=>z (r n)) ∧ a.z₀=actualAxisRepack.symm (w x₀,x₀) ∧
 a.P=(fun n=>actualGraphVerticalPhysicalSlope (u (r n))) ∧ a.P₀=actualGraphVerticalPhysicalSlope w ∧
 margin≤stationaryGraphPressure (G a.s₀) a.P₀ a.z₀ ∧
 ∀j,a.sample j=c30rTod6RimObserverWrittenByItsTrueFiniteGraph Q X μ ν (s (r j)) (z (r j)) (actualGraphVerticalPhysicalSlope (u (r j))):=by
 intro F G z V into window motion lower
 obtain ⟨r,t,y,w,rr,th,yK,ws,sc,xc,zc,jet,_⟩:=
   c30rTod6_one_sequence_of_true_finite_fixed_radius_samples_has_a_common_convergent_parameter_regular_graph_event_and_all_three_actual_slopes_from_just_four_Holder_slots S K Sc Kc KS U SU δ α C ap cp s sp x xp u us uh dh
 let z₀:=actualAxisRepack.symm (w y,y)
 have ze:z₀∈Z:=closed.mem_of_tendsto zc (.of_forall (fun n=>starts (r n)))
 obtain ⟨inO,pA,pB,vc,xr,ex⟩:=window z₀ ze
 have hs:t∈Icc (0:ℝ) 1:=⟨dlo.trans th.1,th.2⟩
 have sn:∀ᶠ n in atTop,s (r n)∈Icc (0:ℝ) 1:=.of_forall (fun n=>⟨dlo.trans (sp _).1,(sp _).2⟩)
 have co:=c30rTod6_moving_positive_cut_samples_converge_in_all_sixteen_true_sharp_slots_from_the_one_original_signed_material_family
   Q X μ ν g O (fun n=>s (r n)) t (fun n=>z (r n)) z₀ sc zc O.isOpen hs sn smooth phys inO pA pB
 have ambient:(pole∈V ∧ MapsTo F V O ∧ ∀t∈Icc (0:ℝ) 1,∀p∈V,0<F p 0→0<F p 1→IsUnit (G t p).det):=Classical.choose_spec (room μ ν μpos νpos)
 have det:=ambient.2.2 t hs z₀ (into ze) pA pB
 have limit:=c30rTod6_the_same_sixteen_true_graph_coefficients_and_three_moving_slopes_pay_the_inverse_and_pressure_limits
   (fun n=>G (s (r n))) (G t) (fun n=>actualGraphVerticalPhysicalSlope (u (r n))) (actualGraphVerticalPhysicalSlope w) (fun n=>z (r n)) z₀ det co jet
 have low:margin≤stationaryGraphPressure (G t) (actualGraphVerticalPhysicalSlope w) z₀:=le_of_tendsto_of_tendsto tendsto_const_nhds limit.2 (rr.tendsto_atTop.eventually lower)
 let a:C30RTod6ActualFiniteRimJetExtraction Q:={
   X:=X, μ:=μ, ν:=ν, k:=k, g:=g, O:=O, velocity:=v,
   s:=fun n=>s (r n), s₀:=t, z:=fun n=>z (r n), z₀:=z₀,
   P:=fun n=>actualGraphVerticalPhysicalSlope (u (r n)), P₀:=actualGraphVerticalPhysicalSlope w,
   sc:=sc, zc:=zc, vc:=vc, jet:=jet, os:=O.isOpen, hs:=hs, sn:=sn, smooth:=smooth, phys:=phys,
   center:=inO, armA:=pA, armB:=pB, xreg:=xr, exterior:=ex, motion:=motion, good:=good, pressure:=mp.trans_le low }
 exact ⟨r,a,w,y,rr,yK,ws,rfl,rfl,rfl,rfl,rfl,rfl,th,rfl,rfl,rfl,rfl,low,fun _=>rfl⟩

/-- The first-jet data provided by the punctured-collar reflection theorem.
The coefficient of the actual finite boost is kept, including the angular
derivative; no value or limit of a lapse is a field of this witness. -/
structure C30RTod6FirstHolderJetOnTheActualReflectedLimit
 {Q:ActualNormalizedErnstPotentials H}(a:C30RTod6ActualFiniteRimJetExtraction Q)(d α C:ℝ) where
 w:SpaceModel→ℝ
 p:SpaceModel
 foot:SpaceModel
 t:ℝ→ℝ
 B:ℝ
 Hc:ℝ
 D:ℝ
 M₀:ℝ
 price:ℝ
 margin:ℝ
 onGraph:actualStationaryGraphWrittenInclusion w p=a.z₀
 Bnon:0≤B
 height:|t d|≤B
 costnon:0≤Hc
 dnon:0≤D
 mnon:0≤M₀
 diff:DifferentiableAt ℝ w foot
 axis:foot 0=0
 trace:∀ᶠ q in 𝓝 foot,q 0=0→w q=0
 mpos:0<margin
 factor:(c30rGlobalL Q a.s₀ (a.X (c30rTod6PhysicalNullRelabel a.μ a.ν a.z₀)))^(1/3:ℝ)≤price
 slope:∀j,a.P₀ a.z₀ j=fderiv ℝ w p (endUnitAxis j)
 lower:margin≤stationaryGraphPressure (c30rTod6FinitePhysicalRegularSharpFamily Q a.X a.μ a.ν a.s₀) a.P₀ a.z₀
 radial:p 0=actualGraphFaceRadialCoordinate a.k t d
 small:actualGraphFaceRadialCoordinate a.k t d≤1
 distance:‖p-foot‖=actualGraphFaceRadialCoordinate a.k t d
 size:|w p|≤M₀*actualGraphFaceRadialCoordinate a.k t d
 radialDerivative:|fderiv ℝ w p (endUnitAxis 0)|≤D
 holder:‖fderiv ℝ w p-fderiv ℝ w foot‖≤Hc*(actualGraphFaceRadialCoordinate a.k t d)^α
 uniformPrice:(price/Real.sqrt margin)*(|a.k| *(1+M₀*D)+Hc*‖c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet (a.velocity a.z₀)‖)*(Real.exp (|a.k| *B))^α≤C

theorem c30rTod6_the_same_joint_tilted_extraction_uses_its_actual_reflected_limiting_first_jet_to_bound_its_true_base_observation
 {Q:ActualNormalizedErnstPotentials H}(a:C30RTod6ActualFiniteRimJetExtraction Q)(d α C:ℝ)
 (dn:0≤d)(ap:0<α)(al:α≤1)(b:C30RTod6FirstHolderJetOnTheActualReflectedLimit a d α C):
 |c30rTod6OriginalRimObserverLapse Q a.last|≤C*d^α:=by
 have price:=c30rTod6_on_the_true_finite_comparison_cut_the_original_stationary_field_has_a_uniform_Holder_lapse_for_the_actual_unit_normal_of_the_base_metric
   Q a.s₀ a.μ a.ν a.X a.P₀ b.w b.p b.foot (a.velocity a.z₀) a.k d b.B α b.Hc b.D b.M₀ b.price b.margin b.t
   dn b.Bnon b.height ap al b.costnon b.dnon b.mnon b.diff b.axis b.trace b.mpos
 dsimp only at price
 rw [b.onGraph] at price
 have cut:=price (a.good _ a.hs _ a.center a.armA a.armB) b.factor
   (a.motion _ a.center a.armA a.armB) (c30rTod6_the_actual_regular_sharp_family_is_symmetric Q a.X a.μ a.ν a.s₀ a.z₀) (c30rTod6_a_true_positive_stationary_graph_pressure_already_forces_a_nonsingular_native_metric_at_its_event _ _ _ a.pressure) b.slope b.lower b.radial b.small b.distance b.size b.radialDerivative b.holder
 have bound:=cut.2.2.trans (mul_le_mul_of_nonneg_right b.uniformPrice (Real.rpow_nonneg dn α))
 change |-c30rGlobalBaseTensor Q a.s₀ _ _ (H.T _)|≤C*d^α
 rw [abs_neg]
 exact bound

/-- Only actual jets are taken from compactness.  The limit has the original
physical normal and scalar, and the collar's strict comparison tolerance
then holds for *every* choice of actual graph and angle on distant fillings. -/
theorem c30rTod6_a_uniform_strict_price_on_the_actual_reflected_finite_limits_gives_the_comparison_for_all_receding_real_graphs_without_an_independent_normal_or_lapse_limit
 (Q:ActualNormalizedErnstPotentials H)(W:ℕ→Type*)(u:∀n,W n→C30RTod6OnePhysicalRimObservation M)
 (C α d η:ℝ)(dp:0<d)(ap:0<α)(al:α≤1)(reserve:C*d^α<η)
 (compact:∀(r:ℕ→ℕ),Tendsto r atTop atTop→∀w:∀j,W (r j),
   ∃(i:ℕ→ℕ)(a:C30RTod6ActualFiniteRimJetExtraction Q),StrictMono i ∧
    (∀ᶠ j in atTop,u (r (i j)) (w (i j))=a.sample j ∨ u (r (i j)) (w (i j))=c30rTod6FlipTheSameRimObserver (a.sample j)) ∧
    Nonempty (C30RTod6FirstHolderJetOnTheActualReflectedLimit a d α C)):
 ∀ᶠ n in atTop,∀w:W n,|c30rTod6OriginalRimObserverLapse Q (u n w)|<η:=by
 have all:=c30rTod5_every_receding_actual_sample_with_a_strict_limiting_rim_reserve_pays_the_uniform_fixed_comparison
   W (fun n w=>|c30rTod6OriginalRimObserverLapse Q (u n w)|) (fun _ _=>0) (C*d^α) η reserve (by
     intro r rr w
     obtain ⟨i,a,mono,physical,⟨regular⟩⟩:=compact r rr w
     have bound:=c30rTod6_the_same_joint_tilted_extraction_uses_its_actual_reflected_limiting_first_jet_to_bound_its_true_base_observation a d α C dp.le ap al regular
     have limit:Tendsto (fun j=>c30rTod6OriginalRimObserverLapse Q (a.sample j)) atTop (𝓝 (c30rTod6OriginalRimObserverLapse Q a.last)):=
       c30rTod6_the_actual_comparison_base_lapse_along_receding_counted_finite_cuts_converges_to_the_same_physical_unit_lapse_at_any_spacelike_tilted_first_jet
       Q a.X a.μ a.ν a.k a.g a.O a.velocity a.s a.s₀ a.z a.z₀ a.P a.P₀ a.sc a.zc a.vc a.jet a.os a.hs a.sn
       a.smooth a.phys a.center a.armA a.armB a.xreg a.exterior a.motion a.good a.pressure
     refine ⟨i,|c30rTod6OriginalRimObserverLapse Q a.last|,0,mono,by simpa using bound,?_,tendsto_const_nhds⟩
     apply limit.abs.congr'
     filter_upwards [physical] with j rep
     rcases rep with h|h
     · rw [h]
     · rw [h,tod6_same_rim_unsigned_observation_is_independent_of_the_two_normal_signs])
 simpa only [sub_zero,abs_abs] using all
/-- Choose the nondegenerate comparison radii once for all original finite
components, before any far-out filling or parameter is selected. Their
individual Hölder exponents and buffer sizes need not agree. -/
theorem c30rTod6_the_actual_finitely_many_positive_gravity_comparison_spheres_have_one_small_true_radius_and_one_eventual_threshold_for_every_existing_graph
 {I:Type*}[Finite I](Q:ActualNormalizedErnstPotentials H)(W:I→ℝ→ℕ→Type*)
 (u:∀i d n,W i d n→C30RTod6OnePhysicalRimObservation M)
 (α C cap:I→ℝ)(rad η:ℝ)(radpos:0<rad)(ηpos:0<η)(ap:∀i,0<α i)(al:∀i,α i≤1)(capPos:∀i,0<cap i)
 (extract:∀i d,0<d→d<cap i→∀(r:ℕ→ℕ),Tendsto r atTop atTop→∀w:∀j,W i d (r j),
   ∃(b:ℕ→ℕ)(a:C30RTod6ActualFiniteRimJetExtraction Q),StrictMono b ∧
    (∀ᶠ j in atTop,u i d (r (b j)) (w (b j))=a.sample j ∨ u i d (r (b j)) (w (b j))=c30rTod6FlipTheSameRimObserver (a.sample j)) ∧
      Nonempty (C30RTod6FirstHolderJetOnTheActualReflectedLimit a d (α i) (C i))):
 ∃d>0,d<rad ∧ (∀i,d<cap i ∧ C i*d^(α i)<η/2) ∧
   ∃n₀:ℕ,∀n≥n₀,∀i,∀w:W i d n,|c30rTod6OriginalRimObserverLapse Q (u i d n w)|<η:=by
 classical
 have small(i:I):∀ᶠ t:ℝ in 𝓝 0,t<cap i ∧ C i*t^(α i)<η/2:=by
   have co:ContinuousAt (fun t:ℝ=>C i*t^(α i)) 0:=
     continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (ap i).le))
   have f:C i*(0:ℝ)^(α i)<η/2:=by rw [Real.zero_rpow (ap i).ne',mul_zero];exact half_pos ηpos
   have radius : ∀ᶠ t:ℝ in 𝓝 0,t<cap i := Iio_mem_nhds (capPos i)
   have cost : ∀ᶠ t:ℝ in 𝓝 0,C i*t^(α i)<η/2 := co.eventually (Iio_mem_nhds f)
   exact radius.and cost
 have together:∀ᶠ t:ℝ in 𝓝 0, t<rad ∧ ∀i,t<cap i ∧ C i*t^(α i)<η/2:=
    Filter.Eventually.and (show ∀ᶠ t:ℝ in 𝓝 0,t<rad from Iio_mem_nhds radpos) (Filter.eventually_all.mpr small)
 obtain ⟨e,ep,U⟩:=Metric.mem_nhds_iff.mp together
 have bp:e/2∈Metric.ball (0:ℝ) e:=by
   rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos ep)]
   exact half_lt_self ep
 have ready:=U bp
 refine ⟨e/2,half_pos ep,ready.1,ready.2,?_⟩
 apply eventually_atTop.mp
 apply Filter.eventually_all.mpr
 intro i
 exact c30rTod6_a_uniform_strict_price_on_the_actual_reflected_finite_limits_gives_the_comparison_for_all_receding_real_graphs_without_an_independent_normal_or_lapse_limit
   Q (W i (e/2)) (u i (e/2)) (C i) (α i) (e/2) η (half_pos ep) (ap i) (al i)
   ((ready.2 i).2.trans (half_lt_self ηpos)) (extract i (e/2) (half_pos ep) (ready.2 i).1)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_a_uniform_strict_price_on_the_actual_reflected_finite_limits_gives_the_comparison_for_all_receding_real_graphs_without_an_independent_normal_or_lapse_limit
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_finitely_many_positive_gravity_comparison_spheres_have_one_small_true_radius_and_one_eventual_threshold_for_every_existing_graph

#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_finite_comparison_rim_constructs_its_moving_normal_extraction_from_four_holder_slots_a_real_material_window_and_the_observed_approximating_angle_margin
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_joint_tilted_extraction_uses_its_actual_reflected_limiting_first_jet_to_bound_its_true_base_observation
