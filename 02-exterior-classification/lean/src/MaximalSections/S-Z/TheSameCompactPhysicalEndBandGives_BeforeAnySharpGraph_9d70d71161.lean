import C30RTod5OneCompactSignedAngularBandOfTheActualParameterFamilyPaysBothNativeRadialVelocitiesInItsChosenSolverChartsR3
import C30RTod5TheSameTwoFutureRadialColumnsInTheActualSharpBandIntegrateTheirRealAngularPhaseAndBothNativePathDirectionsR5

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap TopologicalSpace
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {Q J C E : Type*} [TopologicalSpace Q]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : Q→ℝ}
variable [TopologicalSpace C] [ChartedSpace E C] [Nonempty C] [CompactSpace C]
variable [IsManifold (𝓘(ℝ,E)) ∞ C]
local notation "Iang" => (𝓘(ℝ,E))
local notation "Iband" => (RModel.prod Iang)
local notation "Icurve" => 𝓘(ℝ,ℝ×ℝ)

set_option maxHeartbeats 0 in
/-- The full real stationary graph paths on a co-rotating physical
collar. Either radial orientation is available and the terminal
angle can be prescribed exactly. The actual nonrotating outer
radial line connects both original copies of that same point. -/
theorem c30rTod5_the_same_compact_physical_end_book_has_its_full_two_way_native_path_for_every_parameter_and_the_actual_unrotated_outer_crossing
    {I : Type*} (B : ActualPhysicalDoubleChartCover d I SpaceModel)
    {S : Set ℝ} (W : ActualSignedGenuineSharpPhysicalPieces (J:=J) B S)
    (Sc : IsCompact S) (Sn : S.Nonempty) :
    let X := ActualFillingDouble d
    let _ : ChartedSpace SpaceModel X := B.sameChartedSpace d
    let _ : IsManifold CutModel ∞ X := B.sameDoubleIsManifold d
    ∀ (A : ActualSpatialMetricAtlas X) (F : C30RTod5ActualSameFillingSharpFamily A)
      (j : X→I) (chart : ∀ p,A.chart p=B.chart (j p))
      (same : ∀s∈S,∀ p y,F.G s p y=W.actualTensor s (j p) y)
      (frame : ∀s∈S,∀ p y,y∈(A.chart p).target→
        ∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
          ∀u v,actualFillingPair4 (F.G s p y) u v=graphMinkowskiPair (L u) (L v))
      (P : StationaryFlow C) (PS : ContMDiff Iband Iang ∞ (fun z : ℝ×C=>P.eval z.1 z.2))
      (D : ℝ×C→X) (U : Opens (ℝ×C))
      (all : ∀ (r : ℝ) (y : C),r∈Icc (0:ℝ) 1→(r,y)∈U)
      (DS : ContMDiffOn Iband CutModel ∞ D U)
      (m : ℝ→ℝ) (ms : ContDiff ℝ ∞ m)
      (T : ∀s∈S,∀q : ℝ×C,q.1∈Icc (0:ℝ) 1→
        ((F.G s (D q) (A.chart (D q) (D q)))⁻¹) 0 0<0)
      (hq:∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p) (A.chart p).source),
    let Y (y : C) : E := mfderiv RModel Iang (fun t : ℝ=>P.eval t y) 0 (1:ℝ)
    let K (q : ℝ×C) : (ℝ×E)→L[ℝ]SpaceModel := mfderiv Iband CutModel D q
    (∀s∈S,∀q : ℝ×C,q.1∈Icc (0:ℝ) 1→
      let v := ((1:ℝ),(-m q.1) • K q (0,Y q.2))
      c30rTod5ActualSharpSignedPathPair B W s (D q) v v<0) →
    ∃ k>0,∀s∈S,∀ (N : C30RTod5PhysicalFutureAffineColumn A F s)
      (y : C) (l r : ℝ), (l ∈ Icc (0 : ℝ) 1) → (r ∈ Icc (0 : ℝ) 1) →
      (∃u v : C,
        C30RTod5TrueSharpFilledTimelikeChain A F s N (-k,D (l,u)) (0,D (r,y)) ∧
        C30RTod5TrueSharpFilledTimelikeChain A F s N (0,D (r,y)) (k,D (l,v))) ∧
      ((∀ t,P.eval t y=y) →
        C30RTod5TrueSharpFilledTimelikeChain A F s N (0,D (l,y)) (k,D (r,y)) ∧
        C30RTod5TrueSharpFilledTimelikeChain A F s N (0,D (r,y)) (k,D (l,y))) := by
  intro X inst mani A F j chart same frame P PS D U all DS m ms T hq Y K neg
  letI : ChartedSpace SpaceModel X := inst
  letI : IsManifold CutModel ∞ X := mani
  obtain ⟨ε,ep,price⟩:=
    c30rTod5_one_true_compact_rotating_band_pays_both_native_future_radial_directions_for_every_actual_parameter
      B W Sc Sn A F j chart same frame P PS D U all DS m ms T neg
  let k:=1+ε⁻¹
  refine ⟨k,add_pos zero_lt_one (inv_pos.mpr ep),?_⟩
  intro s hs N y l r hl hr
  let b (p : ℝ×ℝ) : ℝ×C := (p.2,P.eval p.1 y)
  let Ξ := D∘b
  have bs : ContMDiff Icurve Iband ∞ b := by
    have pf : ContMDiff Icurve RModel ∞ (fun z : ℝ×ℝ=>z.1) := contMDiff_iff_contDiff.mpr contDiff_fst
    have ps : ContMDiff Icurve RModel ∞ (fun z : ℝ×ℝ=>z.2) := contMDiff_iff_contDiff.mpr contDiff_snd
    exact ps.prodMk (PS.comp (pf.prodMk contMDiff_const))
  let O : Set (ℝ×ℝ) := b ⁻¹' (U:Set (ℝ×C))
  have Oo:IsOpen O := U.isOpen.preimage bs.continuous
  have dom (θ r : ℝ) (hr : r∈Icc (0:ℝ) 1) : (θ,r)∈O:=all r (P.eval θ y) hr
  have ST : ContMDiffOn Icurve CutModel 1 Ξ O:=
    (DS.of_le (by simp)).comp (bs.contMDiffOn.of_le (by simp)) (fun _ hh=>hh)
  have step := c30rTod5_the_two_native_radial_perturbations_of_one_actual_temporal_band_give_real_paths_with_the_same_integrated_angular_phase_at_every_starting_time
    A F s N hq Ξ O Oo dom ST m ms.continuous ε ep (fun θ r rr h hh=>by
      let x:=Ξ (θ,r)
      exact ⟨x,A.memSource x,price s hs N y θ r rr h hh⟩)
  obtain ⟨a,AB⟩:=step.2 l r hl hr
  obtain ⟨b',BA⟩:=step.2 r l hr hl
  constructor
  · refine ⟨P.eval (-a) y,P.eval b' y,?_ ,?_⟩
    · have h := AB (-k) (-a)
      change C30RTod5TrueSharpFilledTimelikeChain A F s N
        (-k,D (l,P.eval (-a) y)) (-k+k,D (r,P.eval (-a+a) y)) at h
      simpa only [neg_add_cancel,P.zero] using h
    · have h := BA 0 0
      change C30RTod5TrueSharpFilledTimelikeChain A F s N
        (0,D (r,P.eval 0 y)) (0+k,D (l,P.eval (0+b') y)) at h
      simpa only [zero_add,P.zero] using h
  · intro rot
    constructor
    · have h := AB 0 0
      change C30RTod5TrueSharpFilledTimelikeChain A F s N
        (0,D (l,P.eval 0 y)) (0+k,D (r,P.eval (0+a) y)) at h
      simpa only [zero_add,rot] using h
    · have h := BA 0 0
      change C30RTod5TrueSharpFilledTimelikeChain A F s N
        (0,D (r,P.eval 0 y)) (0+k,D (l,P.eval (0+b') y)) at h
      simpa only [zero_add,rot] using h

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_compact_physical_end_book_has_its_full_two_way_native_path_for_every_parameter_and_the_actual_unrotated_outer_crossing
