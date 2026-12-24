import C30RSeatEndsEveryActualNativeRescaledAnnulusOfTheOneCountedExtremeGaussianWriterHasAUniformLinearMetricAndFaradayJetPriceOverTheEntireUnboundedMaterialTimeLine
import C30RSeatEndsTheSameActualChargedGaussianDilationExtendsItsLinearFourTensorJetPricesFromTheNarrowMaterialTubeToAnyFixedFiniteRadialScaleWithoutCuttingTheTrueTimeLineR3
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]


/-- The bounds are in the original physical small parameter. The open
room may be radially large; it is the physical radius εr that is small. -/
structure GenuineSmallRadiusNativeJetLimit (η:ℝ)(U K:Set E)(f:ℝ→E→ℝ)(h:E→ℝ):Prop where
 smooth:∀ε∈Ioo (0:ℝ) η,ContDiffOn ℝ ∞ (f ε) U
 limit:ContDiffOn ℝ ∞ h U
 rate:∀I:List Ix4,∃B≥0,∀ε∈Ioo (0:ℝ) η,∀z∈K,|gncActualOrdinaryWord I (fun z=>f ε z-h z) z|≤B*ε

private theorem exactSmallParameterOfTheGenuineAnnulus {η:ℝ}(hp:0<η){U L S K:Set E}(su:S⊆U)(kl:K⊆L)
 (f:ℝ→E→ℝ)(h:E→ℝ)(price:GenuineCompactMaterialJetLimit U L (fun ε=>f (ε*η)) h):
 GenuineSmallRadiusNativeJetLimit η S K f h:=by
 have frac {ε:ℝ}(ep:ε∈Ioo (0:ℝ) η):ε/η∈Ioo (0:ℝ) 1:=⟨div_pos ep.1 hp,(div_lt_one hp).mpr ep.2⟩
 refine ⟨?_,price.limit.mono su,?_⟩
 · intro ε ep
   have k:ε/η*η=ε:=div_mul_cancel₀ ε hp.ne'
   have q:ContDiffOn ℝ ∞ (f (ε/η*η)) U:=price.smooth _ (frac ep)
   rw [k] at q;exact q.mono su
 · intro I
   obtain ⟨B,hn,bd⟩:=price.rate I
   refine ⟨B/η,div_nonneg hn hp.le,?_⟩
   intro ε ep z hz
   have pr:=bd (ε/η) (frac ep) z (kl hz)
   change |gncActualOrdinaryWord I (fun w=>f (ε/η*η) w-h w) z|≤_ at pr
   rw [div_mul_cancel₀ ε hp.ne'] at pr
   exact pr.trans_eq (by ring)

/-- At every fixed finite ratio scale, the same Gaussian writer on every
actual angular chart still tends to its own eight-field model in all metric
and Faraday coordinate jets, with a true O(ε) uniform over unbounded v. -/
theorem all_genuine_finite_ratio_windows_of_the_original_counted_extreme_material_writer_have_the_same_uniform_metric_and_Faraday_expansion_at_all_material_times
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(z:ℝ×↥c.val)=>Q.actualExpBase (V z,r • N z)
 ∀(i:↥c.val)(A:OriginalNativeChargedHorizonRoom H j i),originalHorizonDataDependOnTheSameActualAngularPlane A.A→
 let Y:=originalChargedGaussianAngularWriter j i
 let g:=restMassActualNativeSpacetimeTensorPull Y H.g
 let F:=restMassActualNativeSpacetimeTensorPull Y H.F

 ∃d>0,d≤A.d ∧ ∀Rmax>0,∃η>0,η≤1 ∧
  let U:=originalChargedGaussianWrittenRoom Rmax (Metric.ball (chartAt Ω i i) d)
  ∀K:Set (ℝ×Ω),IsCompact K→K⊆Ioo (-Rmax) Rmax×ˢMetric.ball (chartAt Ω i i) d→
  let S:={z:E|(axisRead 1 z,chargedGaussianAngleProjection z)∈K}
  ∀k l:Ix4,GenuineSmallRadiusNativeJetLimit η U S (fun ε z=>actualCoordinatePull (actualNHDilation ε) g z k l) (fun z=>A.A.metric z k l) ∧
            GenuineSmallRadiusNativeJetLimit η U S (fun ε z=>actualCoordinatePull (actualNHDilation ε) F z k l) (fun z=>A.A.field z k l):=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 intro Q j i A angular Y g F
 obtain ⟨w,wp,d,dp,_,db,raw⟩:=every_charged_original_limit_room_of_the_same_counted_degenerate_material_end_has_its_full_linear_g_and_F_error_at_all_four_orders_of_any_native_word_uniformly_for_every_real_time R c up T tp D ch u V N model i A angular
 refine ⟨d,dp,db,?_⟩
 intro B bp
 let η:=min 1 (w/(B+1))
 have pp:0<B+1:=by linarith
 have hp:0<η:=lt_min zero_lt_one (div_pos wp pp)
 have small:η*B<w:=(mul_lt_mul_of_pos_left (by linarith : B<B+1) hp).trans_le ((le_div_iff₀ pp).mp (min_le_right _ _))
 let e:=chartAt Ω i
 let W:=originalChargedGaussianWrittenRoom w (Metric.ball (e i) d)
 let U:=originalChargedGaussianWrittenRoom B (Metric.ball (e i) d)
 let G:=actualNHDilation η
 let m:=fun p:ℝ×Ω=>(η*p.1,p.2)
 have mc:Continuous m:=by dsimp only [m];fun_prop
 have axis(z:E):axisRead 1 (G z)=η*axisRead 1 z ∧ chargedGaussianAngleProjection (G z)=chargedGaussianAngleProjection z:=by
   obtain ⟨_,rr,aa,bb⟩:=actualNH_same_native_dilation_axis_reads η z
   exact ⟨rr,Prod.ext aa bb⟩
 have maps{r:ℝ}(b:r∈Ioo (-B) B):η*r∈Ioo (-w) w:=by
   have mx:η*|r|<w:=(mul_lt_mul_of_pos_left (abs_lt.mpr b) hp).trans small
   apply abs_lt.mp;simpa only [abs_mul,abs_of_pos hp] using mx
 have inc:U ⊆G ⁻¹' W:=by
   intro z hz
   change axisRead 1 (G z)∈Ioo (-w) w ∧ axisRead 0 (G z)∈(univ:Set ℝ) ∧ chargedGaussianAngleProjection (G z)∈Metric.ball (e i) d
   rw [(axis z).1,(axis z).2];exact ⟨maps hz.1,mem_univ _,hz.2.2⟩
 have wo:IsOpen W:=(isOpen_Ioo.prod (isOpen_univ.prod Metric.isOpen_ball)).preimage actualSingleNullCollarRead.continuous
 refine ⟨η,hp,min_le_left _ _,?_⟩
 intro UU K kc sub S k l
 let K':=m '' K
 let T':={z:E|(axisRead 1 z,chargedGaussianAngleProjection z)∈K'}
 have cover:K' ⊆ Ioo (-w) w×ˢMetric.ball (e i) d:=by
   rintro z ⟨x,hx,rfl⟩;exact ⟨maps (sub hx).1,(sub hx).2⟩
 have kW:T'⊆W:=fun z hz=>⟨(cover hz).1,mem_univ _,(cover hz).2⟩
 have into:S⊆G ⁻¹' T':=by
   intro z hz
   change (axisRead 1 (G z),chargedGaussianAngleProjection (G z))∈K'
   rw [(axis z).1,(axis z).2];exact mem_image_of_mem m hz
 have raw':=raw K' (kc.image mc) cover
 have scale(z:E)(k l:Ix4):=the_same_physical_charged_gaussian_limit_preserves_each_metric_and_Faraday_component_for_a_true_time_translation_and_radial_dilation_at_the_same_angle A.A angular η hp.ne' z (G z) (axis z).2 (axis z).1 k l
 constructor
 · exact exactSmallParameterOfTheGenuineAnnulus hp inc into _ _ (the_same_original_charged_material_tube_keeps_all_its_true_dilated_metric_or_Faraday_component_prices_on_a_larger_radial_scale g A.A.metric W T' wo kW η (fun z k l=>(scale z k l).1) (fun k l=>(raw' k l).1) k l)
 · exact exactSmallParameterOfTheGenuineAnnulus hp inc into _ _ (the_same_original_charged_material_tube_keeps_all_its_true_dilated_metric_or_Faraday_component_prices_on_a_larger_radial_scale F A.A.field W T' wo kW η (fun z k l=>(scale z k l).2) (fun k l=>(raw' k l).2) k l)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.all_genuine_finite_ratio_windows_of_the_original_counted_extreme_material_writer_have_the_same_uniform_metric_and_Faraday_expansion_at_all_material_times
