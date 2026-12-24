import TOD6_OTHER_END_ACTUAL_NATIVE_RAISED_THREE_SLOTS_ONE_PRESSURE
import TOD6_OTHER_END_ACTUAL_NATIVE_SIGNED_NORMAL_O1_FROM_HESSIAN_SCALAR_R6
import TOD6_OTHER_END_ACTUAL_SAME_WRITTEN_PRESSURE_C1_TANGENT_PRICE_R3
open Filter Set
open scoped Topology Manifold Matrix BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The same original marked end has a uniform tangent pressure price
for every true smooth signed continuation satisfying the native Hessian
identity, including both sheets of the original physical corner. -/
theorem OriginalKIDEndContext.other_end_actual_native_pressure_derivatives_of_true_signed_sheet
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (dual : Bool) :
    let U := fun x => WithLp.toLp 2 (fun i : Ix3 =>
      otherEndNativeRaisedTimeRow s dual i
        (Q.actualOtherEndNativeFrameMetric x,Q.actualOtherEndNativeKillingSkewMatrix x))
    let h := Q.endMetric
    let I := fun y => (h y)⁻¹
    ∃ R ≥ max Q.R 1, ∃ C > 0, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ (f : SpaceModel → ℝ) (n : ℝ),
      ContDiffAt ℝ 2 f x → fderiv ℝ f x ≠ 0 →
      |n| = otherEndWrittenConormalLength I f x →
      (∀ w u, fderiv ℝ f x w = 0 → fderiv ℝ f x u = 0 →
        fderiv ℝ (fderiv ℝ f) x w u -
          fderiv ℝ f x (normCutIntrinsicGamma h x w u) =
            endMatrixPair (Q.endSecond x) w u * n) →
      ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I f U) x ∧
      ∀ w, fderiv ℝ f x w = 0 →
        |fderiv ℝ (otherEndWrittenInwardPairing I f U) x w| ≤
          C*‖x‖^(-1-Q.selectedEnd.exponent)*‖w‖ := by
  intro U h I
  classical
  obtain ⟨R₀,hR₀,B,hB,hData⟩ := Q.other_end_actual_same_original_cut_joint_normal_price_inputs
  obtain ⟨R₁,_,E,hE,hN⟩ := Q.other_end_actual_native_cut_unit_normal_derivative_from_true_signed_hessian
  obtain ⟨R₂,_,P,hP,D,hD,hU⟩ := Q.other_end_actual_native_raised_three_slots_of_one_pressure s dual
  let R := max R₀ (max R₁ R₂)
  let J := max B E
  refine ⟨R,hR₀.trans (le_max_left _ _),9*(J*P*2+2*D*2+2*P*J),by dsimp [J]; positivity,?_⟩
  intro x hx f n hf hdf hn hTG
  let wt := ‖x‖^(-1-Q.selectedEnd.exponent)
  have hw : 0 ≤ wt := Real.rpow_nonneg (norm_nonneg _) _
  have hx₀ : R₀ < ‖x‖ := (le_max_left _ _).trans_lt hx
  have hx₁ : R₁ < ‖x‖ := ((le_max_left R₁ R₂).trans (le_max_right R₀ _)).trans_lt hx
  have hx₂ : R₂ < ‖x‖ := ((le_max_right R₁ R₂).trans (le_max_right R₀ _)).trans_lt hx
  have hNear : ∀ᶠ y in 𝓝 x, R₀ < ‖y‖ :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hx₀
  have hNZ : ∀ᶠ y in 𝓝 x, fderiv ℝ f y ≠ 0 :=
    (hf.fderiv_right (m:=1) (by decide)).continuousAt (isOpen_compl_singleton.mem_nhds hdf)
  have hCanon : ∀ᶠ y in 𝓝 x, 0 < otherEndWrittenConormalLength I f y ∧
      endMatrixPair (h y) (otherEndWrittenUnitConormal I f y) (otherEndWrittenUnitConormal I f y) = 1 ∧
      ∀ u, fderiv ℝ f y u = otherEndWrittenConormalLength I f y *
        endMatrixPair (h y) u (otherEndWrittenUnitConormal I f y) := by
    filter_upwards [hNear,hNZ] with y hy hz
    obtain ⟨he,hFloor,_,_⟩ := hData y hy
    exact other_end_actual_raised_conormal_unit_same_metric (h y) I f y he rfl
      (fun v hv => (show (0:ℝ) < (1/2)*‖v‖^2 by positivity).trans_le (hFloor v)) hz
  obtain ⟨_,hFloor,_,hSlots⟩ := hData x hx₀
  have hV : ‖otherEndWrittenUnitConormal I f x‖ ≤ 2 := by
    have hM := hFloor (otherEndWrittenUnitConormal I f x)
    rw [hCanon.self_of_nhds.2.1] at hM
    nlinarith [norm_nonneg (otherEndWrittenUnitConormal I f x)]
  have hLength := hCanon.self_of_nhds.1
  rw [other_end_actual_conormal_length_same_three_slots] at hLength
  have hUC : ContDiffAt ℝ 1 U x := by
    have hSum (F : Finset Ix3) : ContDiffAt ℝ 1 (fun y => ∑ i ∈ F, U y i • endUnitAxis i) x := by
      induction F using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using
          (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : SpaceModel => (0 : SpaceModel)) x)
      | @insert i F hi hF =>
        have hA : ContDiffAt ℝ 1 (fun y => U y i • endUnitAxis i) x :=
          (hU x hx₂ i).1.smul contDiffAt_const
        simpa only [Finset.sum_insert hi] using hA.add hF
    have hEq : (fun y => ∑ i : Ix3, U y i • endUnitAxis i) = U :=
      funext (fun y => sum_smul_endUnitAxis (U y))
    rw [←hEq]
    exact hSum Finset.univ
  exact other_end_actual_same_written_pressure_C1_and_tangent_price
    h I f U x (fun i j => (hSlots i j).1.of_le (by simp))
    (fun i j => (hSlots i j).2.1.of_le (by simp)) hf hUC (Real.sqrt_pos.mp hLength)
    (hCanon.mono fun _ hz => ⟨hz.1,hz.2.2⟩) 2 P 2 J D wt
    (fun i j => (hSlots i j).2.2.1) (fun i => (hU x hx₂ i).2.1) hV
    (fun i j => (hSlots i j).2.2.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw))
    (fun i => (hU x hx₂ i).2.2)
    (fun w hw' => (hN x hx₁ f n w hf hdf hn (fun u hu => hTG w u hw' hu)).trans
       (mul_le_mul_of_nonneg_right
         (mul_le_mul_of_nonneg_right (le_max_right _ _) hw) (norm_nonneg _)))

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_pressure_derivatives_of_true_signed_sheet


