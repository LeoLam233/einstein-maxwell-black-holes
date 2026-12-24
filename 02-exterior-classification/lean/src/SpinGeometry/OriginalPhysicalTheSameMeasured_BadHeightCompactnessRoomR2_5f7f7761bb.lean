import C30RSeatSpin.OriginalPhysicalTheTrueOpenSharpCoreTileContainsEveryTimeTranslateOfTheSamePhysicalOrbitEvenAtZeroParameter
import C30RTod5ThePhysicalSharpClockAndOneTrueFixedComparisonActuallyProduceTheLocalCompactOrbitRoomR5

/-! This is the original-chart side of the cofinal limit. It uses
one fixed late comparison height, the same measured moving angles,
and the true original parameter family. In particular the open
Lorentz/PDE room is obtained from the actual physical exterior,
not an independently assumed room for the varying fills. -/

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- The genuine original neighborhood and the late-height clock's
actual pressure and future sign select the local compactness room
from the already measured same cofinal moving graph angles. The
construction works at s=0 without presupposing any limiting graph. -/
theorem c30rTod2_one_true_cofinal_core_clock_and_its_actual_measured_moving_angles_pay_the_local_original_compactness_room_without_a_separate_ambient_frame
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (t : ℕ→ℝ) (u : ℕ→C30RBase H→ℝ)
    (s : ℝ) (S : s∈Icc (0:ℝ) 1) (f : c30rOldKillingNormAtBase D p<1)
    (V₀ V : Set SpaceModel) (Vo : IsOpen V) (VV : V⊆V₀)
    (N : ℕ) (w : SpaceModel→ℝ) (wS : ContDiffOn ℝ ∞ w V)
    (c lo hi B : ℝ) (Bp : 0≤B) (v : SpaceModel) :
    let x := c30rModelCenter H p
    let G := fun a=>c30rGSharpFromOriginal D Q p a
    let h := fun n=>c30rNativeHeight H (u n) p
    let T := actualAxisRepack.symm ((1:ℝ),v)
    let θ := c30rTod5TrueComparisonClock w c
    x∈V →
    0<graphActualClockSquare (G s) θ (actualAxisRepack.symm (0,x)) →
    chartB (G s) (actualAxisRepack.symm (0,x)) T T<0 →
    0<fderiv ℝ θ (actualAxisRepack.symm (0,x)) T →
    (∀ n≥N,∀ y∈V,h n y∈Icc lo hi) →
    (∀ n≥N,∀ y∈V,
      let z := actualGraphTiltedRepackImmersion (h n) y
      let n₀ := stationaryGraphNormalCoord (G (t n)) (actualGraphVerticalPhysicalSlope (h n)) z
      (-(chartB (G (t n)) z n₀ (graphActualTemporalObserver (G (t n)) θ z))) ∈ Icc 1 B) →
    Nonempty (C30RTod5SharpCoreComparisonOrbitRoom G t h s x V₀ N) := by
  intro x G h T θ XV temp vertical sign heights measured
  have X : c30rInsideSource H p (actualAxisRepack.symm (0,x)) := c30rBaseOrigin_inside H p
  have F : c30rOriginalF H (c30rSourceRoom D p (actualAxisRepack.symm (0,x)))<1 := f
  obtain ⟨U,Uo,SX,UV,_,GS,lor,stat⟩ :=
    c30rTod2_the_literal_original_sharp_metric_over_one_open_parameter_and_orbit_room_automatically_reads_all_true_times_with_full_Lorentz_and_jet_data
      D Q p s S V Vo x XV X F
  refine c30rTod5_one_real_fixed_comparison_clock_and_original_sharp_family_produce_the_local_bad_height_orbit_room
    G t h s x V₀ V Vo VV N U Uo SX UV w wS c lo hi B Bp v
    GS lor stat temp vertical sign heights ?_
  intro n nN y Y
  have H := measured n nN y (UV Y)
  exact ⟨zero_lt_one.trans_le H.1,H.2⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_one_true_cofinal_core_clock_and_its_actual_measured_moving_angles_pay_the_local_original_compactness_room_without_a_separate_ambient_frame
