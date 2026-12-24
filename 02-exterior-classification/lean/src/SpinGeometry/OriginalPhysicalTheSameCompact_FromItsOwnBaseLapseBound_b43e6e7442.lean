import C30RSeatSpin.OriginalPhysicalTheSameTrueMarkedCutAndItsPositiveRetainedPageSupplyEveryGeometricInputOfTheFixedContinuationCore

/-! A physical base-lapse upper tolerance is a true stationary
pressure lower bound on the very same compact comparison rim.
The original L is chosen once from that rim's attained positive
minimum, so the bound is uniform for every later *actual* solved
graph. No pressure for an unrelated graph or rescaled normal is
used; this feeds the native two-pressure outer-angle comparison. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

theorem c30rTod2_the_true_compact_native_comparison_rim_has_one_pressure_floor_from_its_actual_base_lapse_tolerances
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (δ η : ℝ) (η₀ : 0≤η) (K : Set B) (Kc : IsCompact K)
    (L : ℝ→B→ℝ)
    (lc : ContinuousOn (fun z : ℝ×B=>L z.1 z.2) (Icc δ (1:ℝ)×ˢK))
    (lp : ∀ r∈Icc δ (1:ℝ),∀ x∈K,0<L r x)
    (x₀ : B)
    (lapse : ∀ r∈Icc δ (1:ℝ),∀ u : B→ᵇℝ,C30RTod5ActualNormalizedSharpZero F x₀ r u→
      ∀ x∈K,
        let P := actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x (u∘(A.chart x).symm)
        let N_b := (L r x)^((1:ℝ)/3)/Real.sqrt P
        |N_b-(1+r)/2|≤η ∨ |N_b|≤η) :
    ∃ p₀>0,∀ r∈Icc δ (1:ℝ),∀ u : B→ᵇℝ,C30RTod5ActualNormalizedSharpZero F x₀ r u→
      ∀ x∈K,p₀≤actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x (u∘(A.chart x).symm) := by
  let S := Icc δ (1:ℝ)×ˢK
  have Sc : IsCompact S := isCompact_Icc.prod Kc
  by_cases non : S.Nonempty
  · obtain ⟨z,zS,zmin⟩ := Sc.exists_isMinOn non lc
    let a := L z.1 z.2
    let b := 1+η
    let ell := a^((1:ℝ)/3)/b
    have ap : 0<a := lp z.1 zS.1 z.2 zS.2
    have bp : 0<b := by dsimp only [b]; linarith only [η₀]
    have eP : 0<ell := div_pos (Real.rpow_pos_of_pos ap _) bp
    refine ⟨ell^2,by positivity,?_⟩
    intro r R u U x X
    let P := actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x (u∘(A.chart x).symm)
    have aL : a≤L r x := zmin (show (r,x)∈S from ⟨R,X⟩)
    have posP : 0<P := U.2.2.1 x (A.chart x x) ((A.chart x).map_source (A.memSource x))
    have sp : 0<Real.sqrt P := Real.sqrt_pos.mpr posP
    let N_b := (L r x)^((1:ℝ)/3)/Real.sqrt P
    have NB : N_b≤b := by
      rcases lapse r R u U x X with h|h
      · have h' : N_b-(1+r)/2≤η := le_trans (le_abs_self _) h
        dsimp only [b]
        linarith only [h',R.2]
      · exact (le_trans (le_abs_self _) h).trans (by dsimp only [b]; linarith)
    have raw : (L r x)^((1:ℝ)/3)≤b*Real.sqrt P := (div_le_iff₀ sp).mp NB
    have small : a^((1:ℝ)/3)≤b*Real.sqrt P :=
      (Real.rpow_le_rpow ap.le aL (by norm_num)).trans raw
    have E : ell≤Real.sqrt P := (div_le_iff₀ bp).mpr (by rwa [mul_comm])
    have e : ell^2≤(Real.sqrt P)^2 := (sq_le_sq₀ eP.le sp.le).2 E
    rw [Real.sq_sqrt posP.le] at e
    exact e
  · refine ⟨1,zero_lt_one,?_⟩
    intro r R u U x X
    exact (non ⟨(r,x),R,X⟩).elim

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_true_compact_native_comparison_rim_has_one_pressure_floor_from_its_actual_base_lapse_tolerances
