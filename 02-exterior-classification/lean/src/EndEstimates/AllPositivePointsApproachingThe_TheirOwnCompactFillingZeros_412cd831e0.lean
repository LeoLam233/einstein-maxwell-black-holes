import C30RTod6TheSameOriginalRecedingMaximalFillingsOnAllLatePhysicalCutsProduceAnActualMeasuredAnnulusForThePositiveHalfGlobalLimit
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford
open TopologicalSpace
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace C]

private theorem ownCentralWeightedAxisWithinTheTrueRectangle (B R A t:ℝ)(rp:0<R)(ap:0<A)(height:|t|≤B):
 actualAxisRepack.symm (t,endUnitAxis 0)∈c30rTod5ClosedRectangularPhysicalComparisonBox B R A:=by
 change t∈Icc (-B) B ∧ (endUnitAxis 0) 0∈Icc (Real.exp (-R)) (Real.exp R) ∧ (endUnitAxis 0) 1∈Icc (-A) A ∧ (endUnitAxis 0) 2∈Icc (-A) A
 have h0:(endUnitAxis 0) 0=1:=by simp [endUnitAxis]
 have h1:(endUnitAxis 0) 1=0:=by simp [endUnitAxis]
 have h2:(endUnitAxis 0) 2=0:=by simp [endUnitAxis]
 rw [h0,h1,h2]
 exact ⟨abs_le.mp height,⟨Real.exp_le_one_iff.mpr (by linarith only [rp]),Real.one_le_exp_iff.mpr rp.le⟩,⟨neg_nonpos.mpr ap.le,ap.le⟩,⟨neg_nonpos.mpr ap.le,ap.le⟩⟩

private theorem ownFixedParameterSmoothMetricSlice (q:ℝ)(W:Set (ℝ×E))(f:ℝ×E→ℝ)(sm:ContDiffOn ℝ ∞ f W):
 ContDiffOn ℝ ∞ (fun y=>f (q,y)) ((fun y:E=>(q,y)) ⁻¹' W):=by
 let p:E→ℝ×E:=fun y=>(q,y)
 have cs:ContDiff ℝ ∞ p:=contDiff_const.prodMk contDiff_id
 exact sm.comp cs.contDiffOn (fun _ hz=>hz)

attribute [local irreducible] chartB graphActualClockSquare graphActualTemporalObserver stationaryGraphNormalCoord stationaryGraphPressure

/-- The numerical angle and the central clock floor are chosen once for the
actual end, before its positive points, their radii, the compact zeros and the
subsequence. Cancellation of the squared radius is explicit: the unscaled
clock costs τ/r², not a floor taken separately on each annulus. -/
theorem c30rTod6_the_actual_complete_positive_end_gives_the_same_clock_floor_in_every_physical_radius_and_one_angle_for_the_real_compact_zeros_even_as_their_test_points_approach_the_missing_face
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)
 (θ:C→OpenPartialHomeomorph C Ω)(X:C→E→M)(g:C→ℝ→Cov2)(O:C→Opens E)(near:C→Set C)
 (κ μ ν B:ℝ)(source:∀i,near i⊆(θ i).source)
 (book:c30rTod6ThisActualCompactFiniteGravityEndHasOneUniformCentralSlopePrice H Q θ X g O near κ μ ν B):
 ∃τ M₀:ℝ,0<τ ∧ 1≤M₀ ∧ ∀p₀:C,∃i:C,p₀∈near i ∧ ∀K:Set V,IsCompact K→
 ∃(S₀:Set V)(ε₀:ℝ),IsCompact S₀ ∧ K⊆S₀ ∧ 0<ε₀ ∧ ∃a₀:ℝ,0≤a₀ ∧ ∀ε∈Ioc (0:ℝ) ε₀,
 let y:=(θ i) p₀
 let G:=fun s=>c30rTod6OriginalPhysicalPositiveZoom (X i) (c30rGlobalSharpTensor Q s) μ ν κ ε y
 let page:=fun (x:V)(s:ℝ)=>c30rTod6OriginalPhysicalPositiveZoom (X i) (c30rGlobalSharpTensor Q s) μ ν κ (ε*x 0) (y+ε • (x 1,x 2))
 (∀x∈K,0<x 0→∀s∈Icc (0:ℝ) 1,∀t:ℝ,|t|≤B→let w:=actualAxisRepack.symm (t,endUnitAxis 0)
   IsUnit ((page x s) w).det ∧ ((page x s) w).transpose=(page x s) w ∧
   (∃T:E≃L[ℝ]E,∀v v',chartB (page x s) w v v'=graphMinkowskiPair (T v) (T v')) ∧
   (page x s) w 0 0≤ -τ ∧ ((page x s) w)⁻¹ 0 0≤ -τ ∧ ∀j k,|(page x s) w j k|≤a₀) ∧
 ∀(s:ℕ→ℝ)(h:ℕ→V→ℝ)(F:C30RTod6OriginalUncutPhysicalFillingGeometry G s h),(∀n,s n∈Icc (0:ℝ) 1)→
 (∀C₀:Set V,IsCompact C₀→C₀⊆S₀→(∀q∈C₀,0<q 0)→∀ᶠ n in atTop,C₀⊆F.uncut n ∧ ∀q∈C₀,|h n q|≤B)→
 ∀Kx:Set V,IsCompact Kx→Kx⊆K→(∀x∈Kx,0<x 0)→∀ᶠ n in atTop,∀x∈Kx,
 let z:=actualGraphTiltedRepackImmersion (h n) x
 let p:=actualGraphVerticalPhysicalSlope (h n)
 let N:=stationaryGraphNormalCoord (G (s n)) p z
 |h n x|≤B ∧ x∈F.uncut n ∧ 0<stationaryGraphPressure (G (s n)) p z ∧ N=F.observer n x ∧
 τ/(x 0)^2≤graphActualClockSquare (G (s n)) (axisRead 0) z ∧
 -chartB (G (s n)) z N (graphActualTemporalObserver (G (s n)) (axisRead 0) z)≤M₀:=by
 classical
 obtain ⟨I,V₀,τ,m,ca,tp,mp,localBook,chain⟩:=c30rTod6_the_original_physical_finite_end_book_has_one_common_scale_for_the_positive_parts_of_all_moving_windows_inside_a_single_compact_angular_and_radial_cap_including_windows_approaching_its_zero_face H Q θ X g O near κ μ ν B source book
 refine ⟨τ,m,tp,mp,?_⟩
 intro p₀
 obtain ⟨i,_,pi,loc⟩:=chain p₀
 refine ⟨i,(localBook i).2.2.2 pi,?_⟩
 intro K kc
 let ce:=(2*κ)⁻¹
 let R:=1+(2*B+2)/ce
 let A:=1+(2*B+2)/(ca i)
 let φ:=c30rTod5TrueRectangularLogWallClock ce (ca i) (B+1)
 let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
 obtain ⟨a,b,c,L,rp,ap,a0,_,_,_,prices⟩:=loc
 let box:Set V:={q:V| |c30rTod5FiniteComparisonLog R q|≤R ∧ |q 1|≤A ∧ |q 2|≤A}
 let moved:V×V→V:=fun q=>c30rTod6TrueRindlerSpatialRecenter (q.1 0) (q.1 1,q.1 2) q.2
 have slot (k:Ix3):Continuous (fun q:V×V=>q.1 k):=(PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) k).comp continuous_fst
 have moveC:Continuous moved:=(((slot 1).smul (continuous_const (y:=endUnitAxis 1))).add ((slot 2).smul (continuous_const (y:=endUnitAxis 2)))).add ((slot 0).smul continuous_snd)
 obtain ⟨_,bc,_,_,_,_,coords,_⟩:=c30rTod5_the_same_smooth_local_maximal_graph_needs_no_height_and_angle_extension_inside_its_actual_positive_ray_box R A rp ap
 let S₀:=K∪moved '' (K×ˢbox)
 obtain ⟨ε₀,ep,all⟩:=prices K kc
 refine ⟨S₀,ε₀,kc.union ((kc.prod bc).image moveC),subset_union_left,ep,a,a0,?_⟩
 intro ε he y G page
 let geo:=fun (x:V)(hx:x∈K)(px:0<x 0)=>(all ε he x hx px).2
 have floors (x:V)(hx:x∈K)(px:0<x 0)(v:ℝ)(hv:v∈Icc (0:ℝ) 1)(t:ℝ)(ht:|t|≤B) :
   τ/(x 0)^2≤graphActualClockSquare (G v) (axisRead 0) (actualAxisRepack.symm (t,x)) := by
   let w:=actualAxisRepack.symm (t,endUnitAxis 0)
   have wz:w∈Z:=ownCentralWeightedAxisWithinTheTrueRectangle B R A t rp ap ht
   obtain ⟨W,zw,_,gw⟩:=(geo x hx px).1
   obtain ⟨tim,res⟩:=((geo x hx px).2 v hv).1 w wz
   exact (c30rTod6_on_a_true_positive_buffered_radial_interval_all_original_heights_have_actual_time_and_inverse_time_floors_and_bounded_physical_coefficients_from_their_same_recentered_metric_values (X i) (c30rGlobalSharpTensor Q v) μ ν κ ε y x t (x 0) (x 0) τ a px le_rfl le_rfl tp a0 (((gw v hv).2.2 w (zw wz)).1) tim.1 tim.2 res.gVal).1
 constructor
 · intro x hx px v hv t ht w
   have wz:w∈Z:=ownCentralWeightedAxisWithinTheTrueRectangle B R A t rp ap ht
   obtain ⟨W,zw,_,gw⟩:=(geo x hx px).1
   obtain ⟨det,sym,lor⟩:=(gw v hv).2.2 w (zw wz)
   obtain ⟨tt,res⟩:=((geo x hx px).2 v hv).1 w wz
   exact ⟨det,sym,lor.1,tt.1,tt.2,res.gVal⟩
 · intro s h F sp paid Kx comp subset pos
   obtain ⟨C₀,cc,inc,descr,prepare⟩:=c30rTod6_one_compact_family_of_real_uncut_positive_fillings_pays_its_geometric_normal_angle_and_original_maximality_at_every_point_of_the_entire_same_closed_buffer H Q (X i) (g i) (O i) μ ν κ ε y Kx comp pos B R A m rp ap φ
      (fun q hq=>⟨(geo q (subset hq) (pos q hq)).1,fun v hv=>((geo q (subset hq) (pos q hq)).2 v hv).2⟩)
   have within:C₀⊆S₀:=by
     intro q hq
     obtain ⟨v,hv,w,hw,eq⟩:=descr q hq
     exact Or.inr ⟨(v,w),⟨subset hv,hw⟩,eq⟩
   have positive(q:V)(hq:q∈C₀):0<q 0:=by
     obtain ⟨v,hv,w,hw,rfl⟩:=descr q hq
     have wr:0<w 0:=(Real.exp_pos _).trans_le ((coords w).mp hw).1.1
     simpa [c30rTod6TrueRindlerSpatialRecenter,endUnitAxis] using mul_pos (pos v hv) wr
   filter_upwards [paid C₀ cc within positive] with n reg
   intro x xx
   let open4:Opens E:=⟨(fun z:E=>(s n,z)) ⁻¹' F.space,F.openSpace.preimage (continuous_const.prodMk continuous_id)⟩
   let Vn:ℕ→Set V:=fun _=>F.uncut n
   have keep:C₀⊆⋃k,Vn k:=fun v hv=>mem_iUnion.mpr ⟨0,reg.1 hv⟩
   obtain ⟨k,done_⟩:=prepare Vn (fun _=>F.openUncut n) (fun _ _ _=>Subset.rfl) keep
   have lower(q:V)(hq:q∈Kx):τ/(q 0)^2≤graphActualClockSquare (G (s n)) (axisRead 0) (actualGraphTiltedRepackImmersion (h n) q):=
      floors q (subset hq) (pos q hq) _ (sp n) _ (reg.2 _ (inc hq))
   have cost:=done_ k le_rfl (s n) (sp n) (h n) (F.observer n) open4 (fun j k=>ownFixedParameterSmoothMetricSlice (s n) F.space (fun q:ℝ×E=>G q.1 q.2 j k) (F.smooth j k))
      (fun z hz=>⟨(F.det (s n,z) hz).ne,F.sym (s n,z) hz⟩) (fun q hq=>F.event n hq) (F.graphS n) (F.obsS n) (F.intrinsic n) reg.2
      (fun q hq=>(div_pos tp (sq_pos_of_pos (pos q hq))).trans_le (lower q hq)) x xx
   exact ⟨reg.2 _ (inc xx),reg.1 (inc xx),cost.1,cost.2.1,lower x xx,cost.2.2.2.2.2.1⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_complete_positive_end_gives_the_same_clock_floor_in_every_physical_radius_and_one_angle_for_the_real_compact_zeros_even_as_their_test_points_approach_the_missing_face
