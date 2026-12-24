import TOD6_OTHER_END_ACTUAL_NATIVE_JOINT_NORMAL_PRICE_INPUTS_R2
import TOD6_OTHER_END_ACTUAL_NATIVE_NORMAL_PRICE_ALL_THREE_TERMS_SCALAR_R6
import TOD6_OTHER_END_ACTUAL_CONORMAL_LENGTH_C1_SAME_SQUARE_R2
import TOD6_OTHER_END_ACTUAL_ONE_TRUE_SIGNED_SHEET_PAYS_COMPLETE_COVARIANT_NORMAL_PAIRING_R2
open Set Filter Function
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The canonical normalized vector of this actual cut function satisfies
an exact Weingarten identity, with the sign of its original null sheet.
The C¹ normal and the nearby unit constraint refer to this same vector. -/
theorem OriginalKIDEndContext.other_end_actual_canonical_signed_sheet_has_exact_native_Weingarten_pairings
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ max Q.R 1, ∀ x : SpaceModel, R < ‖x‖ → ∀ (f : SpaceModel → ℝ) (σ : ℝ) (w : SpaceModel),
      let I := fun y => (Q.endMetric y)⁻¹
      let h := Q.endMetric
      let v := otherEndWrittenUnitConormal I f
      let s := otherEndWrittenConormalLength I f
      ContDiffAt ℝ 2 f x → fderiv ℝ f x ≠ 0 →
      (∀ u, fderiv ℝ f x u=0 →
        fderiv ℝ (fderiv ℝ f) x w u - fderiv ℝ f x (normCutIntrinsicGamma h x w u) =
          -(σ*s x)*endMatrixPair (Q.endSecond x) w u) →
      ContDiffAt ℝ 1 v x ∧ (∀ᶠ y in 𝓝 x, endMatrixPair (h y) (v y) (v y)=1) ∧
        ∀ u, endMatrixPair (h x) (fderiv ℝ v x w+normCutIntrinsicGamma h x w (v x)) u =
          -σ*endMatrixPair (Q.endSecond x) w u +
          σ*endMatrixPair (Q.endSecond x) w (v x)*endMatrixPair (h x) (v x) u := by
  obtain ⟨R,hR,C,_,hData⟩ := Q.other_end_actual_same_original_cut_joint_normal_price_inputs
  refine ⟨R,hR,?_⟩
  intro x hx f σ w I h v s hf hD hTG
  obtain ⟨hDet,hFloor,hSym,hSlots⟩ := hData x hx
  have hOpen : IsOpen {z : SpaceModel | R < ‖z‖} :=
    isOpen_lt continuous_const continuous_norm
  have hNear : ∀ᶠ y in 𝓝 x, R < ‖y‖ := hOpen.mem_nhds hx
  have hfD : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m:=1) (by decide)
  have hNe : ∀ᶠ y in 𝓝 x, fderiv ℝ f y ≠ 0 :=
    hfD.continuousAt (isOpen_compl_singleton.mem_nhds hD)
  have hCanon : ∀ᶠ y in 𝓝 x, 0 < s y ∧ endMatrixPair (h y) (v y) (v y) = 1 ∧
      ∀ u, fderiv ℝ f y u = s y * endMatrixPair (h y) u (v y) := by
    filter_upwards [hNear,hNe] with y hy hn
    obtain ⟨hY,hyF,_,_⟩ := hData y hy
    exact other_end_actual_raised_conormal_unit_same_metric
      (h y) I f y hY rfl (fun z hz => (show (0:ℝ) < (1/2)*‖z‖^2 by positivity).trans_le (hyF z)) hn
  have hP : 0 < s x := hCanon.self_of_nhds.1
  have hQ : 0 < ∑ i : Ix3, fderiv ℝ f x (endUnitAxis i) *
      ∑ j : Ix3, I x i j * fderiv ℝ f x (endUnitAxis j) := by
    change 0 < otherEndWrittenConormalLength I f x at hP
    rw [other_end_actual_conormal_length_same_three_slots] at hP
    exact Real.sqrt_pos.mp hP
  have hvC := other_end_actual_written_unit_conormal_C1_same_normal I f x
    (fun i j => ((hSlots i j).2.1).of_le (by simp)) hf hQ
  have hsC := other_end_actual_conormal_length_C1_same_square I f x
    (fun i j => ((hSlots i j).2.1).of_le (by simp)) hf hQ
  have hUnit := hCanon.mono (fun _ hy => hy.2.1)
  have hRow (u : SpaceModel) : ∀ᶠ y in 𝓝 x,
      fderiv ℝ f y u = s y * endMatrixPair (h y) (v y) u := by
    filter_upwards [hCanon,hNear] with y hy hY
    rw [hy.2.2 u,(hData y hY).2.2.1 u (v y)]
  let L := (otherEndCutBilinearWritten (Q.endSecond x) w).toLinearMap
  let k := σ • L
  have hK (z : SpaceModel) : k z=σ*endMatrixPair (Q.endSecond x) w z := by
    change σ*otherEndCutBilinearWritten (Q.endSecond x) w z=_
    rw [other_end_actual_cut_bilinear_written_reads_matrix]
  have hSymNear : ∀ᶠ y in 𝓝 x, ∀ a b, endMatrixPair (h y) a b = endMatrixPair (h y) b a :=
    hNear.mono fun y hy => (hData y hy).2.2.1
  have hRes := other_end_actual_one_signed_cut_sheet_pays_its_complete_covariant_normal_pairing
    h f s v x w k hP.ne' (fun i j => ((hSlots i j).1.differentiableAt (by simp)))
    hDet hSymNear hvC.differentiableAt_one hsC.differentiableAt_one hf hUnit hRow
    (fun z hz => by
      have hZero : fderiv ℝ f x z=0 := by rw [(hRow z).self_of_nhds,hz,mul_zero]
      rw [hTG z hZero,hK]
      ring)
  refine ⟨hvC,hUnit,?_⟩
  intro z
  rw [hRes,hK,hK,neg_mul]

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_canonical_signed_sheet_has_exact_native_Weingarten_pairings
