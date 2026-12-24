import C30RTod6ThePressureOfOnePhysicalReferenceClockIsIndependentOfTheReceivingStationaryTileOfEachActualRetainedRootAtAnyOfItsGenuineTimes
import C30RTod6TheRealTimelikeOriginalOrbitBoundsTheFullNativeAngleOfItsContactGraphWithEveryFixedTemporalClockBeforeChoosingTheVanishingParameter
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local instance : ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace

local instance : IsManifold CutModel ∞ (C30RBase H):=H.actualOrbitIsManifold

private theorem c30rTod6_finite_real_sum_continuous_at_zero {ι:Type*}
    (f : ι → ℝ → ℝ) (cf : ∀ i, ContinuousAt (f i) 0) (S : Finset ι) :
    ContinuousAt (fun t => ∑ i ∈ S, f i t) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) 0)
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (cf a).add ih

/-- Coordinate-free of any concrete spacetime construction: a single
fixed-covector contraction inherits coefficient continuity in the parameter.
Keeping this cast in the scalar topology avoids reducing the full metric. -/
private theorem c30rTod6_fixed_covector_on_parameter_slice {X:Type*} [TopologicalSpace X]
    (A : ℝ × X → Matrix Ix4 Ix4 ℝ) (c : Ix4 → ℝ) (z : X)
    (reg : ∀ i j : Ix4, ContinuousAt (fun w : ℝ × X => A w i j) ((0:ℝ),z)) :
    ContinuousAt (fun s : ℝ => -(∑ i : Ix4, c i * (∑ j : Ix4, A (s,z) i j*c j))) 0 := by
  have cut : ContinuousAt (fun s : ℝ => (s,z)) 0 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have coeff (i j : Ix4) : ContinuousAt (fun s : ℝ => A (s,z) i j) 0 := by
    exact (reg i j).tendsto.comp cut.tendsto
  have row (i : Ix4) : ContinuousAt (fun s : ℝ => ∑ j : Ix4, A (s,z) i j * c j) 0 :=
    c30rTod6_finite_real_sum_continuous_at_zero
      (fun (j : Ix4) (s : ℝ) => A (s,z) i j * c j)
      (fun j => (coeff i j).mul continuousAt_const) Finset.univ
  have whole : ContinuousAt (fun s : ℝ => ∑ i : Ix4, c i*(∑ j : Ix4, A (s,z) i j*c j)) 0 :=
    c30rTod6_finite_real_sum_continuous_at_zero
      (fun (i : Ix4) (s : ℝ) => c i*(∑ j : Ix4, A (s,z) i j*c j))
      (fun i => continuousAt_const.mul (row i)) Finset.univ
  exact whole.neg

/-- At a single event the covector of the chosen physical clock is fixed;
its true inverse-metric contraction is continuous through s=0 without
first constructing a zero-parameter compact filling. -/
theorem c30rTod6_the_one_fixed_original_temporal_covector_at_a_genuine_event_has_a_continuous_sharp_pressure_at_parameter_zero
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H)(z:SpaceTimeModel)(inside:c30rInsideSource H p z)
    (f:c30rOriginalF H (c30rSourceRoom N p z)<1)(θ:SpaceTimeModel→ℝ):
    ContinuousAt (fun r:ℝ=>graphActualClockSquare (c30rGSharpFromOriginal N Q p r) θ z) 0:=by
  let G:=fun r=>c30rGSharpFromOriginal N Q p r
  let U:=c30rTod5ActualOpenRawSharpRoom N Q p
  obtain ⟨Uo,GS,frame⟩:=c30rTod5_the_original_open_sharp_parameter_room_is_one_full_native_Lorentz_chart_family N Q p
  have here:((0:ℝ),z)∈U:=c30rTod5_the_closed_actual_parameter_interval_lives_inside_one_genuinely_open_original_metric_room_where_expected N Q p z inside 0 ⟨le_rfl,zero_le_one⟩ (Or.inr f)
  let A : ℝ × SpaceTimeModel → Matrix Ix4 Ix4 ℝ := fun w => (G w.1 w.2)⁻¹
  have dd(w:ℝ×SpaceTimeModel)(mem:w∈U):(G w.1 w.2).det≠0:=(frame w mem).1.ne
  have I(i j:Ix4):ContinuousAt (fun w:ℝ×SpaceTimeModel=>A w i j) ((0:ℝ),z):=
    (actualMatrix_inverse_coefficient_contDiffOn U (fun w:ℝ×SpaceTimeModel=>G w.1 w.2) GS dd i j).continuousOn.continuousAt (Uo.mem_nhds here)
  let c:=graphActualClockCovector θ z
  change ContinuousAt (fun r:ℝ=> -(∑ i:Ix4,c i*(∑ j:Ix4,A (r,z) i j*c j))) 0
  exact c30rTod6_fixed_covector_on_parameter_slice A c z I

/-- A lower bound seen on any genuine tile of the varying positive
fillings remains a lower bound at *any specified true original chart*
through that event at s=0, at any specified true time. There is no
continuity assumption on the compactified manifolds or a choice of
negative-side extensions. -/
theorem c30rTod6_the_pressure_floor_measured_on_some_actual_receiving_tile_of_every_late_root_is_the_floor_of_the_specified_true_original_chart_at_zero
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (p q:C30RBase H)(E:OpenPartialHomeomorph (C30RBase H) SpaceModel)(qE:q∈E.source)
    (O:Set (C30RBase H))(Oo:IsOpen O)(qO:q∈O)(w:C30RBase H→ℝ)(wc:ContMDiffOn CutModel RModel ∞ w O)
    (t c a:ℝ)(inside:c30rInsideSource H p (actualAxisRepack.symm (t,E q)))
    (f:c30rOriginalF H (c30rSourceRoom N p (actualAxisRepack.symm (t,E q)))<1)
    (B:ℕ→Type*)[∀n,TopologicalSpace (B n)][∀n,T2Space (B n)][∀n,CompactSpace (B n)]
    [∀n,ChartedSpace SpaceModel (B n)][∀n,IsManifold CutModel ∞ (B n)]
    (A:∀n,ActualSpatialMetricAtlas (B n))(F:∀n,C30RTod5ActualSameFillingSharpFamily (A n))
    (s:ℕ→ℝ)(lim:Tendsto s atTop (𝓝 0))
    (P:∀n,OpenPartialHomeomorph (C30RBase H) (B n))(op:∀n,O⊆(P n).source)
    (pi:∀n,ContMDiffOn CutModel CutModel ∞ (P n).symm (P n).target)
    (ac:∀n k,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ ((A n).chart k).symm ((A n).chart k).target)
    (late:∀ᶠn in atTop,(∃k:B n,C30RTod6OneTrueUnchangedChartOfThisMovingFilling
          (A n) (F n) (s n) (P n) O E k (c30rGSharpFromOriginal N Q p (s n))) ∧
       ∃(E':OpenPartialHomeomorph (C30RBase H) SpaceModel)(k':B n)(g:Cov2)(t':ℝ),
         q∈E'.source ∧ C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A n) (F n) (s n) (P n) O E' k' g ∧
         a≤graphActualClockSquare g (c30rTod5TrueComparisonClock (w∘E'.symm) c) (actualAxisRepack.symm (t',E' q))):
    a≤graphActualClockSquare (c30rGSharpFromOriginal N Q p 0) (c30rTod5TrueComparisonClock (w∘E.symm) c) (actualAxisRepack.symm (t,E q)):=by
  classical
  let θ:=c30rTod5TrueComparisonClock (w∘E.symm) c
  let z:=actualAxisRepack.symm (t,E q)
  have cont:=c30rTod6_the_one_fixed_original_temporal_covector_at_a_genuine_event_has_a_continuous_sharp_pressure_at_parameter_zero N Q p z inside f θ
  apply isClosed_Ici.mem_of_tendsto (cont.tendsto.comp lim)
  filter_upwards [late] with n both
  obtain ⟨⟨k,own⟩,E',k',g,t',qE',other,paid⟩:=both
  have kO:({q}:Set (C30RBase H))⊆O:=singleton_subset_iff.mpr qO
  obtain ⟨b,bc,near⟩:=c30rTod2_the_same_fixed_physical_height_pads_smoothly_on_each_actual_retained_positive_page
      (P n) (pi n) {q} O isCompact_singleton Oo kO (op n) w wc
  have cs(k:B n):ContDiffOn ℝ 2 (b∘((A n).chart k).symm) ((A n).chart k).target:=
    (contMDiffOn_iff_contDiffOn.mp (bc.comp_contMDiffOn (ac n k))).of_le (by simp)
  have original:=c30rTod6_the_same_original_reference_clock_has_exactly_its_centered_native_pressure_in_every_true_receiving_chart_at_all_actual_times
      (A n) (F n) (s n) (P n) E O Oo (op n) q qO qE k _ w b cs (near q (mem_singleton q)) own t c
  have selected:=c30rTod6_the_same_original_reference_clock_has_exactly_its_centered_native_pressure_in_every_true_receiving_chart_at_all_actual_times
      (A n) (F n) (s n) (P n) E' O Oo (op n) q qO qE' k' g w b cs (near q (mem_singleton q)) other t' c
  exact (paid.trans_eq selected).trans_eq original.symm
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_one_fixed_original_temporal_covector_at_a_genuine_event_has_a_continuous_sharp_pressure_at_parameter_zero
#print axioms EMClassification.Tod4.c30rTod6_the_pressure_floor_measured_on_some_actual_receiving_tile_of_every_late_root_is_the_floor_of_the_specified_true_original_chart_at_zero
