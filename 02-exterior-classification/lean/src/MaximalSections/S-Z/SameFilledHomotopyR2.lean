import C30RLead14CompactControl
import C30RLead14TrueStationaryLimitGlueR2
import TOD4_TOD5_GRAPH_ACTUAL_THE_ORIGINAL_STATIONARY_DIAGONAL_IS_AN_EXACT_NORMALIZED_ZERO_ON_THE_SAME_FILLED_PHYSICAL_ATLAS_R4
import Mathlib.Topology.Sequences

namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section

variable {B : Type*} [PseudoMetricSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

private def actualNativeRadiusThreshold (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

private theorem actualNativeRadiusThreshold_positive (n : ℕ) :
    0<actualNativeRadiusThreshold n := inv_pos.mpr (by positivity)

private theorem actualNativeRadiusThreshold_antitone : Antitone actualNativeRadiusThreshold := by
  intro a b ab
  change ((b:ℝ)+1)⁻¹≤((a:ℝ)+1)⁻¹
  have R : (a:ℝ)≤(b:ℝ) := by exact_mod_cast ab
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith only [R])

private theorem actualNativeRadiusThreshold_zero : Tendsto actualNativeRadiusThreshold atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  exact tendsto_inv_atTop_zero.comp h

/-- Finite samples, genuine regraphs of potential bad heights,
and ordinary native stationary limit rooms are kept separate.
The latter are only asked for on tails with an actual positive
lapse floor, already obtained by the bad-height exclusion. -/
structure C30RTod5GenuineShiftLimitRooms
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A) (s : ℝ)
    (t : ℕ→ℝ) (u : ℕ→(B→ᵇℝ)) where
  L : ℕ→B→ℝ
  lapse : ∀ n x,L n x=actualFillingCenteredNativeLapse A D (t n) x (u n∘(A.chart x).symm)
  sign : ∀ n x,0≤L n x
  a : ℝ
  b : ℝ
  heights : ∀ n x,u n x∈Icc a b
  tilted : ∀ (x : B) (h : ℝ) (i : ℕ→ℕ) (q : ℕ→B),
    Tendsto i atTop atTop →
    Tendsto (fun k => (q k,u (i k) (q k))) atTop (𝓝 (x,h)) →
    Tendsto (fun k => L (i k) (q k)) atTop (𝓝 0) →
    Nonempty (C30RLead14PhysicalBadRoom (fun n=>(u n:B→ℝ)) L i q x h)
  nativeSlope : ∀ (r : ℕ→ℕ),Tendsto r atTop atTop → ∀ δ>0,
    (∀ n x,δ≤L (r n) x) →
    ∀ x : B,∃ C≥0,∀ᶠ y in 𝓝 x,∀ n,
      ‖u (r n) y-u (r n) x‖≤C*‖A.chart x y-A.chart x x‖
  nativeRooms : ∀ (r : ℕ→ℕ),Tendsto r atTop atTop → ∀ δ>0,
    (∀ n x,δ≤L (r n) x) →
    ∀ p y,y∈(A.chart p).target →
      Nonempty (C30RLead14PhysicalStationaryLimitGerm A D s (u∘r) p y)

set_option maxHeartbeats 0 in
/-- On one fixed true compact double, the topological continuation
is for the exact original stationary PDE, not its projected
residual and not a collection of independent local solvers.
Each limiting parameter uses only the real moving finite graphs.
The lapse first gains a positive floor; one uniform height
subsequence then lets all local smooth stationary rooms glue. -/
theorem c30rTod5_one_real_filled_ADM_problem_has_the_entire_smooth_shift_continuation
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (D : ActualFillingNativeADMAtlas A)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (Lor : ∀ s p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt s p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b))
    (time : ∀ p y,y∈(A.chart p).target→((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
    (cross : ∀ p y,y∈(A.chart p).target→∀ i : Ix3,
      ((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) i.succ 0=0)
    (x₀ : B)
    (rooms : ∀ (s : Icc (0:ℝ) 1) (t : ℕ→Icc (0:ℝ) 1) (u : ℕ→B→ᵇℝ),
      Tendsto t atTop (𝓝 s) →
      (∀ n,ContMDiff CutModel RModel ∞ (u n:B→ℝ) ∧ u n x₀=0 ∧
        D.pressureAdmissible (t n).val (u n) ∧
        actualFillingCompactADMPhysicalResidual A D (t n).val (u n)=0) →
      Nonempty (C30RTod5GenuineShiftLimitRooms A D s.val (fun n=>(t n).val) u)) :
    ∀ s∈Icc (0:ℝ) 1,C30RLead14SmoothActualFilledMaximalHeight A D x₀ s := by
  classical
  let P := Icc (0:ℝ) 1
  let E : Set P := {s|C30RLead14SmoothActualFilledMaximalHeight A D x₀ s.val}
  have eo : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro s S
    have T := c30rLead14_actual_closed_filling_smooth_maximal_solvability_is_open
      A D he hq Lor x₀ s.val S
    exact continuous_subtype_val.continuousAt.tendsto.eventually T
  have ec : IsClosed E := by
    apply isClosed_of_closure_subset
    intro s S
    obtain ⟨t,T,Tlim⟩ := mem_closure_iff_seq_limit.mp S
    have r (n : ℕ) : C30RLead14SmoothActualFilledMaximalHeight A D x₀ (t n).val := T n
    choose u U using r
    obtain ⟨R⟩ := rooms s t u Tlim U
    obtain ⟨k,_,k₀,lower⟩ := c30rLead14_uniform_actual_lapse_from_local_physical_regraphs
      (fun n=>(u n:B→ℝ)) R.L actualNativeRadiusThreshold actualNativeRadiusThreshold_antitone
      actualNativeRadiusThreshold_positive actualNativeRadiusThreshold_zero R.sign
      (univ : Set B) isCompact_univ 0 R.a R.b
      (fun _ _=>Eventually.of_forall (fun y n _=>R.heights n y))
      (fun x _=>R.tilted x)
    let r (n : ℕ) := k+n
    have rlim : Tendsto r atTop atTop := tendsto_atTop_mono (fun n=>Nat.le_add_left n k) tendsto_id
    have rlo (n : ℕ) (x : B) : actualNativeRadiusThreshold k≤R.L (r n) x :=
      (lower _ (Nat.le_add_right k n) x (mem_univ x)).le
    obtain ⟨w,i,il,wlim⟩ := c30rLead14_native_chart_slopes_and_height_price_give_one_uniform_original_limit
      A (u∘r) R.a R.b (fun n x=>R.heights (r n) x)
      (R.nativeSlope r rlim _ k₀ rlo)
    let j := r∘i
    have jl : Tendsto j atTop atTop := rlim.comp il.tendsto_atTop
    exact c30rLead14_uniform_original_limit_patches_the_actual_returned_maximal_germs A D s.val hq
      (u∘j) w wlim x₀ (fun n=>(U (j n)).2.1)
      (R.nativeRooms j jl _ k₀ (fun n x=>rlo (i n) x))
  letI : PreconnectedSpace P := Subtype.preconnectedSpace isPreconnected_Icc
  have eb : (⟨0,le_rfl,zero_le_one⟩:P)∈E :=
    (c30rLead14_same_static_filled_equation_starts_and_opens_its_smooth_maximal_solubility
      A D he hq Lor time cross x₀).1
  have eq : E=univ := (show IsClopen E from ⟨ec,eo⟩).eq_univ ⟨_,eb⟩
  intro s S
  have a : (⟨s,S⟩:P)∈E := eq.symm ▸ mem_univ _
  exact a

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_real_filled_ADM_problem_has_the_entire_smooth_shift_continuation
