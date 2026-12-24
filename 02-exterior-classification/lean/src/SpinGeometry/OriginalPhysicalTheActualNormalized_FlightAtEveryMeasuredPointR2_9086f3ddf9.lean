import C30RTod6TheSameAllParameterGenuineFiniteBoxForcesTheOriginalKillingNormStrictlyBelowOneAndItsActualNativeLorentzFrame

/-! The normalized positive end zoom reads the same tensor at the
same actual four-dimensional event on every pair of tangent columns.
Nondegeneracy of the measured matrix itself pays the required point
differentiability and injectivity of its real material flight. No
independently chosen physical coframe or extra immersion input. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic Tod3.StationaryRicci Tod3.Recovery
open scoped Topology BigOperators ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]

theorem c30rTod2_the_same_true_normalized_positive_physical_zoom_reads_all_original_tensor_pairs_and_supplies_its_actual_full_rank_spacetime_flight
    (h : MetricField M) (X : E→M) (μ ν κ ε : ℝ) (y : Ω) (z : E) :
    let f := fun w : E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ w
    let U := X∘f
    let G := c30rTod6OriginalPhysicalPositiveZoom X h μ ν κ ε y
    IsUnit (G z).det →
    MDifferentiableAt STModel STModel U z ∧ Function.Injective (mfderiv STModel STModel U z) ∧ ∀ u v,
      chartB G z u v=(ε⁻¹)^2*h (U z) (mfderiv STModel STModel U z u) (mfderiv STModel STModel U z v) := by
  intro f U G Gn
  let D := fderiv ℝ f z
  let A := mfderiv NativeSpaceTimeModel STModel X (f z)
  let S : E→L[ℝ]TVec (X (f z)) := ε⁻¹ • (A.comp D)
  let P := normalizedRindlerShapeJacobian f z
  let raw := restMassActualNativeSpacetimeTensorPull X h
  have entry (i j : Ix4) : G z i j=h (X (f z)) (S (eAxis i)) (S (eAxis j)) := by
    have eq : (P.transpose*raw (f z)*P) i j=h (X (f z)) (A (D (eAxis i))) (A (D (eAxis j))) := calc
      _=chartB raw (f z) (D (eAxis i)) (D (eAxis j)) :=
        norm_frame_pull_reads_actual_cov raw (f z) (fun k=>D (eAxis k)) i j
      _=_ := actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings h X (f z) (D (eAxis i)) (D (eAxis j))
    change (ε⁻¹^2)*((P.transpose*raw (f z)*P) i j)=
      h (X (f z)) (ε⁻¹ • A (D (eAxis i))) (ε⁻¹ • A (D (eAxis j)))
    rw [eq]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have pair (u v : E) : chartB G z u v=h (X (f z)) (S u) (S v) := by
    rw [chartB_eval]
    simp_rw [entry]
    conv_rhs => rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun k _=>?_))
    ring
  have Si : Injective S := by
    intro u v eq
    apply horizon_chartB_injective_of_det G z Gn
    ext w
    rw [pair,pair,eq]
  have Xd : MDifferentiableAt STModel STModel X (f z) := by
    by_contra nd
    have Az : A=0 := mfderiv_zero_of_not_mdifferentiableAt nd
    have ez : S (eAxis 0)=S 0 := by
      change ε⁻¹ • A (D (eAxis 0))=ε⁻¹ • A (D 0)
      rw [Az]
      rfl
    have c := congrArg (fun a : E=>a 0) (Si ez)
    norm_num [eAxis] at c
  have fd : DifferentiableAt ℝ f z := by
    have ψ := (both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1
    have cf : ContDiff ℝ ∞ f := contDiff_const.add (ψ.const_smul ε)
    exact cf.contDiffAt.differentiableAt (by simp)
  have ud : MDifferentiableAt STModel STModel U z := Xd.comp z fd.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have reads (v : E) : mfderiv STModel STModel U z v=A (D v) := by
    have c := mfderiv_comp_apply (I:=STModel) (I':=STModel) (I'':=STModel)
      z Xd fd.hasFDerivAt.hasMFDerivAt.mdifferentiableAt v
    rw [fd.hasFDerivAt.hasMFDerivAt.mfderiv] at c
    exact c
  have ui : Injective (mfderiv STModel STModel U z) := by
    intro u v hu
    apply Si
    have row : A (D (u : E))=A (D (v : E)) := (reads (u : E)).symm.trans (hu.trans (reads (v : E)))
    exact congrArg (fun w : TVec (X (f z))=>ε⁻¹ • w) row
  refine ⟨ud,ui,?_⟩
  intro u v
  rw [pair,reads,reads]
  change h (X (f z)) ((ε⁻¹) • A (D u)) ((ε⁻¹) • A (D v))=
    (ε⁻¹)^2*h (X (f z)) (A (D u)) (A (D v))
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_true_normalized_positive_physical_zoom_reads_all_original_tensor_pairs_and_supplies_its_actual_full_rank_spacetime_flight
