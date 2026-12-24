import C30RTod5EveryActualBadHeightOfTheOldFixedFillingProducesItsOwnPhysicalRegraphR10
import C30RTod5TheActualLapseFloorProducesEveryUnrotatedOldLimitRoomR4
import C30RTod5TheActualLapseFloorAndPhysicalNormalBookGiveUniformOldStationaryHeightsR2
import C30RTod5SameFilledHomotopyR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric MeasureTheory
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section

variable {B : Type*} [PseudoMetricSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

/-- From the actual bound paid by the true compact filling's real
causal paths, construct all the rest of the closedness argument.
The same normalized maximal graph first pays the real future
normal price, then each possible bad height has its own physical
tilted room, and the resulting positive lapse uses the genuine old
stationary coordinate to produce all maximal limit germs. -/
theorem c30rTod5_the_actual_old_shift_limit_rooms_are_produced_from_the_filled_causal_height_book
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (Lor : ∀ t p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt t p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b))
    (time : ∀ p y,y∈(A.chart p).target→((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
    (x₀ : B) (b : ℝ) (b0 : 0≤b)
    (height : ∀ t∈Icc (0:ℝ) 1,∀ u : B→ᵇℝ,
      ContMDiff CutModel RModel ∞ (u:B→ℝ)→u x₀=0→D.pressureAdmissible t u→
      actualFillingCompactADMPhysicalResidual A D t u=0→∀ x,|u x|≤b)
    (s : Icc (0:ℝ) 1) (t : ℕ→Icc (0:ℝ) 1) (u : ℕ→B→ᵇℝ)
    (ts : Tendsto t atTop (𝓝 s))
    (U : ∀ n,ContMDiff CutModel RModel ∞ (u n:B→ℝ) ∧ u n x₀=0 ∧
      D.pressureAdmissible (t n).val (u n) ∧
      actualFillingCompactADMPhysicalResidual A D (t n).val (u n)=0) :
    Nonempty (C30RTod5GenuineShiftLimitRooms A D s.val (fun n=>(t n).val) u) := by
  let T := Icc (0:ℝ) 1
  let a := fun n=>(t n).val
  let L := fun n x=>actualFillingCenteredNativeLapse A D (a n) x (u n∘(A.chart x).symm)
  have Tc : IsCompact T := isCompact_Icc
  have ta : Tendsto a atTop (𝓝 s.val) := continuous_subtype_val.continuousAt.tendsto.comp ts
  have H (n : ℕ) (x : B) : u n x∈Icc (-b) b :=
    abs_le.mp (height (a n) (t n).property (u n) (U n).1 (U n).2.1 (U n).2.2.1 (U n).2.2.2 x)
  have Bn : -b≤b := by linarith only [b0]
  have uc (n : ℕ) (p : B) :
      ContDiffOn ℝ ∞ (u n∘(A.chart p).symm) (A.chart p).target :=
    contMDiffOn_iff_contDiffOn.mp
      ((U n).1.comp_contMDiffOn (he p))
  have signed (n : ℕ) (x : B) : 0<L n x := by
    change 0<(Real.sqrt (actualFillingCenteredNativePressure A D (a n) x (u n∘(A.chart x).symm)))⁻¹
    apply inv_pos.mpr
    apply Real.sqrt_pos.mpr
    exact (U n).2.2.1 x (A.chart x x) ((A.chart x).map_source (A.memSource x))
  refine ⟨{
    L := L, lapse := fun _ _=>rfl, sign := fun n x=>(signed n x).le,
    a := -b, b := b, heights := H, tilted := ?_, nativeSlope := ?_, nativeRooms := ?_ }⟩
  · intro x h i q il move bad
    exact c30rTod5_any_actual_old_filling_bad_height_has_its_own_true_centered_maximal_regraph_on_the_same_stationary_orbits
      A D Lor time T Tc (-b) b Bn a (fun n=>(t n).property) s.val ta (fun n=>(u n:B→ℝ))
      (fun n=>(u n).continuous) uc H (fun n=>(U n).2.2.1) (fun n=>(U n).2.2.2) x h i q il move bad
  · intro r rl δ δ0 lower
    exact c30rTod5_one_fixed_maximal_filling_with_the_recovered_actual_lapse_has_equicontinuous_original_stationary_heights
      A D Lor time T Tc (-b) b Bn (a∘r) (fun n=>(t (r n)).property) (fun n=>(u (r n):B→ℝ))
      (fun n=>(u (r n)).continuous) (fun n=>uc (r n)) (fun n=>H (r n))
      (fun n=>(U (r n)).2.2.1) (fun n=>(U (r n)).2.2.2) δ δ0 lower
  · intro r rl δ δ0 lower p y Y
    exact c30rTod5_one_old_fixed_filling_with_its_own_positive_lapse_and_bounded_heights_produces_all_original_stationary_limit_rooms
      A D Lor time T Tc (-b) b Bn (a∘r) (fun n=>(t (r n)).property) s.val (ta.comp rl)
      (u∘r) (fun n=>uc (r n)) (fun n=>H (r n)) (fun n=>(U (r n)).2.2.1)
      (fun n=>(U (r n)).2.2.2) δ δ0 lower p y Y

/-- At every shift parameter on this one genuine compact filling,
there is an actual smooth maximal height solving its full native
equation. The remaining geometric input is only the scalar height
price from that filling's real two-direction paths; neither a
pre-chosen limit graph nor the existence of a native chart limit
is a premise. -/
theorem c30rTod5_the_actual_old_temporal_filling_closes_its_full_smooth_shift_continuation_with_only_its_true_causal_height_price
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (D : ActualFillingNativeADMAtlas A)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (Lor : ∀ t p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt t p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b))
    (time : ∀ p y,y∈(A.chart p).target→((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
    (cross : ∀ p y,y∈(A.chart p).target→∀ i : Ix3,
      ((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) i.succ 0=0)
    (x₀ : B) (b : ℝ) (b0 : 0≤b)
    (height : ∀ t∈Icc (0:ℝ) 1,∀ u : B→ᵇℝ,
      ContMDiff CutModel RModel ∞ (u:B→ℝ)→u x₀=0→D.pressureAdmissible t u→
      actualFillingCompactADMPhysicalResidual A D t u=0→∀ x,|u x|≤b) :
    ∀ s∈Icc (0:ℝ) 1,C30RLead14SmoothActualFilledMaximalHeight A D x₀ s :=
  c30rTod5_one_real_filled_ADM_problem_has_the_entire_smooth_shift_continuation
    A D he hq Lor time cross x₀
    (c30rTod5_the_actual_old_shift_limit_rooms_are_produced_from_the_filled_causal_height_book
      A D he Lor time x₀ b b0 height)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_old_shift_limit_rooms_are_produced_from_the_filled_causal_height_book
#print axioms EMClassification.Tod4.c30rTod5_the_actual_old_temporal_filling_closes_its_full_smooth_shift_continuation_with_only_its_true_causal_height_price
