import C30RTod6TheSameOriginalRecedingMaximalFillingsOnAllLatePhysicalCutsProduceAnActualMeasuredAnnulusForThePositiveHalfGlobalLimit
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford
open TopologicalSpace
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V"=>SpaceModel
local notation "E"=>SpaceTimeModel
local notation "Ω"=>(ℝ×ℝ)

/-- Finitely late-on-each-positive-compact is enough, even when the compact reference cap touches the missing face and the cut sequence is not monotone. The actual gap at step n is the largest positive radius still missing from that very cut's receiving domain. -/
theorem c30rTod6_the_largest_missing_positive_radius_of_the_actual_filling_on_a_compact_cap_vanishes_if_every_strictly_positive_compact_is_eventually_present
 {Y:Type*}[TopologicalSpace Y](S:Set Y)(compact:IsCompact S)(ρ:Y→ℝ)(sc:Continuous ρ)
 (U:ℕ→Set Y)(cover:∀K:Set Y,IsCompact K→K⊆S→(∀x∈K,0<ρ x)→∀ᶠ n in atTop,K⊆U n):
 ∃b:ℕ→ℝ,Tendsto b atTop (𝓝 0) ∧ (∀n,0≤b n) ∧ ∀n,∀x∈S,b n<ρ x→x∈U n:=by
 classical
 obtain ⟨B,ub⟩:BddAbove (ρ '' S):=(compact.image sc).bddAbove
 let Vn:=fun n:ℕ=>insert (0:ℝ) (ρ '' (S \ U n))
 have nonempty(n:ℕ):(Vn n).Nonempty:=⟨0,mem_insert _ _⟩
 have bounded(n:ℕ):BddAbove (Vn n):=by
   refine ⟨max 0 B,?_⟩
   intro v hv
   rcases Set.mem_insert_iff.mp hv with eq|⟨x,hx,rfl⟩
   · simpa only [eq] using (le_max_left (0:ℝ) B)
   · exact (ub (mem_image_of_mem ρ hx.1)).trans (le_max_right 0 B)
 let gap:=fun n=>sSup (Vn n)
 have pos(n:ℕ):0≤gap n:=le_csSup (bounded n) (mem_insert _ _)
 refine ⟨gap,?_,pos,?_⟩
 · apply Metric.tendsto_nhds.mpr
   intro ε ep
   let K:=S∩ρ ⁻¹' Ici (ε/2)
   have cK:IsCompact K:=compact.inter_right (isClosed_Ici.preimage sc)
   have used:=cover K cK inter_subset_left (fun x hx=>(half_pos ep).trans_le hx.2)
   filter_upwards [used] with n hn
   rw [Real.dist_eq,sub_zero,abs_of_nonneg (pos n)]
   refine lt_of_le_of_lt ?_ (half_lt_self ep)
   apply csSup_le (nonempty n)
   intro v hv
   rcases Set.mem_insert_iff.mp hv with eq|⟨x,hx,rfl⟩
   · simpa only [eq] using (half_pos ep).le
   · exact le_of_lt (lt_of_not_ge (fun xhi=>hx.2 (hn ⟨hx.1,xhi⟩)))
 · intro n x hx bx
   by_contra miss
   have present:ρ x∈Vn n:=Set.mem_insert_of_mem _ (mem_image_of_mem ρ (show x∈S \ U n from ⟨hx,miss⟩))
   exact bx.not_ge (le_csSup (bounded n) present)

variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace C]
private def c30rTod6RestrictGeometryToItsNamedTrueRecedingHeightPage
 (G:ℝ→Cov2)(s:ℕ→ℝ)(u:ℕ→V→ℝ)(F:C30RTod6OriginalUncutPhysicalFillingGeometry G s u)
 (U:ℕ→Set V)(oo:∀n,IsOpen (U n)):C30RTod6OriginalUncutPhysicalFillingGeometry G s u:=
 { F with
   uncut := fun n=>F.uncut n∩U n
   openUncut := fun n=>(F.openUncut n).inter (oo n)
   event := fun n _ h=>F.event n h.1
   graphS := fun n=>(F.graphS n).mono inter_subset_left
   obsS := fun n=>(F.obsS n).mono inter_subset_left
   intrinsic := fun n x h=>F.intrinsic n x h.1 }

/-- No single radial wall estimate for a prescribed F.uncut is required. In particular the physical native family with tilted roots on its own open receding domain can now feed the punctured compactness argument by actual eventual positive-compact inclusion alone. -/
theorem c30rTod6_the_actual_original_receding_native_zeros_need_only_eventual_coverage_on_true_positive_compacts_and_their_native_height_bound_to_produce_all_buffered_annular_measurements_in_one_common_original_scale
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)
 (θ:C→OpenPartialHomeomorph C Ω)(X:C→E→M)(g:C→ℝ→Cov2)(O:C→Opens E)(near:C→Set C)
 (κ μ ν B:ℝ)(Bnon:0≤B)(source:∀i,near i⊆(θ i).source)
 (book:c30rTod6ThisActualCompactFiniteGravityEndHasOneUniformCentralSlopePrice H Q θ X g O near κ μ ν B):
 ∀p₀:C,∃i:C,p₀∈near i ∧ ∀Kcap:Set V,IsCompact Kcap→∃S₀:Set V,IsCompact S₀ ∧
 (∃R A:ℝ,0<R ∧ 0<A ∧ S₀=(fun q:V×V=>c30rTod6TrueRindlerSpatialRecenter (q.1 0) (q.1 1,q.1 2) q.2) ''
 (Kcap ×ˢ {y:V| |c30rTod5FiniteComparisonLog R y|≤R ∧ |y 1|≤A ∧ |y 2|≤A})) ∧
 ∃ε₀>0,∀ε∈Ioc (0:ℝ) ε₀,
 ∀(z:V)(r:ℝ),0<r→closedBall z (2*r)⊆Kcap→(∀x∈closedBall z (2*r),0<x 0)→
 let G:=fun a=>c30rTod6OriginalPhysicalPositiveZoom (X i) (c30rGlobalSharpTensor Q a) μ ν κ ε ((θ i) p₀)
 ∀(δ:ℝ)(s:ℕ→ℝ)(u:ℕ→V→ℝ)(F:C30RTod6OriginalUncutPhysicalFillingGeometry G s u),
 (∀n,s n∈Icc δ 1)→0≤δ→
 (∀v∈Icc δ 1,∀x∈closedBall z (2*r),∀t:ℝ,|t|≤B→(v,actualAxisRepack.symm (t,x))∈F.space)→
 ∀U:ℕ→Set V,(∀n,IsOpen (U n))→
 (∀K:Set V,IsCompact K→K⊆S₀→(∀x∈K,0<x 0)→∀ᶠ n in atTop,K⊆F.uncut n∩U n)→
 (∀n,∀q∈S₀,0<q 0→q∈U n→|u n q|≤B)→
 ∃a:C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u,
 a.z=z ∧ a.R=r ∧ a.H=B:=by
 classical
 intro p₀
 obtain ⟨i,hi,along⟩:=
    c30rTod6_the_actual_original_finite_end_atlas_and_just_the_one_receding_family_of_geometric_maximal_fillings_produce_their_measured_full_annulus_including_its_clock_floor_and_all_buffered_normal_angles H Q θ X g O near κ μ ν B Bnon source book p₀
 refine ⟨i,hi,?_⟩
 intro Kcap kc
 obtain ⟨S₀,cp,descr,ε₀,ep,alongε⟩:=along Kcap kc
 refine ⟨S₀,cp,descr,ε₀,ep,?_⟩
 intro ε he z r rp inside positive G δ s u F band dp registered U oo eventuallyCovered heights
 let F':=c30rTod6RestrictGeometryToItsNamedTrueRecedingHeightPage G s u F U oo
 let ρ:V→ℝ:=fun x=>ε*x 0
 have sc:Continuous ρ:=continuous_const.mul ((EuclideanSpace.proj 0:V→L[ℝ]ℝ).continuous)
 have covered(K:Set V)(cc:IsCompact K)(sk:K⊆S₀)(pos:∀x∈K,0<ρ x):∀ᶠ n in atTop,K⊆F'.uncut n:=
   eventuallyCovered K cc sk (fun x hx=>(mul_pos_iff_of_pos_left he.1).mp (pos x hx))
 obtain ⟨wall,converges,_,openAt⟩:=c30rTod6_the_largest_missing_positive_radius_of_the_actual_filling_on_a_compact_cap_vanishes_if_every_strictly_positive_compact_is_eventually_present S₀ cp ρ sc F'.uncut covered
 exact alongε ε he z r rp inside positive δ s u F' band dp registered wall converges
       (fun n q sq _ greater=>openAt n q sq greater)
       (fun n q sq pos hq=>heights n q sq pos hq.2)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_largest_missing_positive_radius_of_the_actual_filling_on_a_compact_cap_vanishes_if_every_strictly_positive_compact_is_eventually_present
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_original_receding_native_zeros_need_only_eventual_coverage_on_true_positive_compacts_and_their_native_height_bound_to_produce_all_buffered_annular_measurements_in_one_common_original_scale
