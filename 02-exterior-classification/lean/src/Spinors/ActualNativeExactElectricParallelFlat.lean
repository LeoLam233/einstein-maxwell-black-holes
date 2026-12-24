import integration_tod3.SpinActualNativeOpenParallelFlatness
import integration_tod3.SpinActualNativeArbitraryWeightedCurrent
import integration_tod3.SpinActualPlusCoordinateJet
import integration_tod3.PairedFluxPhysicalSides

/-! The real three-axis recovered limit is the spinor in the original
improved connection. Only the original vanishing c and exact physical
electric field convert its EPlus coefficient to du. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10500000

theorem actual_native_plus_coordinate_exact_electric_gives_improved_zero
    (h : SpatialCov2) (u : SpaceModel→ℝ) (q : SpaceModel→Spin) (x : SpaceModel) (i : Ix3)
    (P : actualNativeSpinPartial i q x=
      actualNativePlusCoordinateLower h x (actualNativeFrameD h u x) i (q x)) :
    actualNativeSpinImprovedCov h u i q x=0 := by
  let E := (actualSpinFrame (h x)).transpose.mulVec (fun j=>normCutSpatialPartial u x j)
  let V : Tangent := fun j=>actualSpinCoframe (h x) j i
  let γ := actualNativeSpinFrameGamma h x i
  have S (v : Spin) : (1/2:ℝ) • v=(1/2:ℂ) • v := by
    funext j
    change ((↑(1/2:ℝ):ℂ)*v j)=(1/2:ℂ)*v j
    norm_num
  change actualNativeSpinPartial i q x= -writtenSpinConnection γ (q x)-
    (1/2:ℝ) • clV E (clV V (q x)) at P
  rw [S] at P
  change actualNativeSpinPartial i q x+writtenSpinConnection γ (q x)+
    (1/2:ℂ) • clV E (clV V (q x))=0
  rw [P]
  abel

theorem actual_same_paired_EPlus_eq_electric_after_curvature_zero
    (S : ActualPairSlot) (E X : V3) (b : ℝ) (hc : S.c=0) :
    EPlus S E X b=E := by
  unfold EPlus EStar
  rw [hc]
  have C : cross3 X (0 : V3)=0 := by
    funext j
    fin_cases j <;> simp [cross3]
  rw [C,smul_zero,smul_zero,sub_zero,sub_zero]

theorem actual_native_open_allowed_parallel_limit_where_same_E_is_exact_flattens_metric
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u : SpaceModel→ℝ)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (U : ContDiffOn ℝ ∞ u Ω)
    (sy : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (po : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (S : SpaceModel→ActualPairSlot) (E X : SpaceModel→Tangent) (b : SpaceModel→ℝ)
    (hc : ∀ y∈Ω,(S y).c=0) (exactE : EqOn E (actualNativeFrameD h u) Ω)
    (q : SpaceModel→Spin) (Q : ∀ a,ContDiffOn ℝ ∞ (fun y=>q y a) Ω)
    (par : ∀ y∈Ω,∀ i,actualNativeSpinPartial i q y=
      actualNativePlusCoordinateLower h y (EPlus (S y) (E y) (X y) (b y)) i (q y))
    (x : SpaceModel) (hx : x∈Ω) (nz : q x≠0) (i j : Ix3) :
    actualNativeOriginalRiemannMatrix (nativeSpinConformalMetric h (fun y=>Real.exp (u y))) i j x=0 := by
  apply actual_native_open_improved_parallel_gives_same_conformal_flat Ω O h u H U sy po x hx q Q _ nz i j
  intro y hy k
  apply actual_native_plus_coordinate_exact_electric_gives_improved_zero
  rw [←exactE hy,←actual_same_paired_EPlus_eq_electric_after_curvature_zero (S y) (E y) (X y) (b y) (hc y hy)]
  exact par y hy k

#print axioms actual_native_plus_coordinate_exact_electric_gives_improved_zero
#print axioms actual_same_paired_EPlus_eq_electric_after_curvature_zero
#print axioms actual_native_open_allowed_parallel_limit_where_same_E_is_exact_flattens_metric
end
end EMClassification.Tod3.SpinClifford