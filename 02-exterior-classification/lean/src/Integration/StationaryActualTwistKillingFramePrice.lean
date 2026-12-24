import integration_tod3.StationaryActualBoxKilling
import TOD2_NORM_ORIGINAL_KID_COMMON_ACTUAL_LIMIT_R13
import TOD2_NORM_ORIGINAL_GLOBAL_KILLING_SKEW_R2
import TOD4_AF_CONTRACTION_ORTHONORMAL_PRICE_R3

/-! Transfer the proven actual KID skew derivative price, in the
original normal+coordinate cut frame, to any genuine orthonormal
tangent frame with the known Euclidean coefficient bound. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci Tod4
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def actualCutRawFrameCoordinates (u : Ix3→SpaceModel) (i : Ix4) : Ix4→ℝ :=
  Fin.cases (fun j=>if j=0 then 1 else 0) (fun i=>Fin.cases 0 (fun j=>u i j)) i

theorem actual_cutRawFrame_coefficient_price (u : Ix3→SpaceModel)
    (hu : ∀ i,‖u i‖≤2) (i j : Ix4) :
    |actualCutRawFrameCoordinates u i j|≤2 := by
  induction i using Fin.cases with
  | zero => simp only [actualCutRawFrameCoordinates,Fin.cases_zero]; split <;> norm_num
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [actualCutRawFrameCoordinates]
    | succ j =>
      change |u i j|≤2
      exact (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u i) j : |u i j|≤‖u i‖).trans (hu i)

theorem actual_cutRawFrame_reexpand (j N : SpaceModel→SpaceTimeModel)
    (x : SpaceModel) (u : Ix3→SpaceModel) (i : Ix4) :
    Fin.cases (N x) (fun i=>fderiv ℝ j x (u i)) i=
      ∑ a,actualCutRawFrameCoordinates u i a • normCutWrittenFrame j N x a := by
  induction i using Fin.cases with
  | zero =>
    simp [actualCutRawFrameCoordinates,normCutWrittenFrame,ite_smul]
  | succ i =>
    have b := congrArg (fderiv ℝ j x) (sum_smul_endUnitAxis (u i))
    rw [Fin.sum_univ_succ]
    simp only [actualCutRawFrameCoordinates,Fin.cases_zero,Fin.cases_succ,normCutWrittenFrame,
      zero_smul,zero_add]
    simpa only [map_sum,map_smul] using b.symm

theorem actual_writtenKilling_rawFrame_reads (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (hx : H.R<‖x‖) (a b : Ix4) :
    let p := H.selectedEnd.ι x
    let z := H.endMap p x
    let e := normCutWrittenFrame (H.endMap p) (H.normOriginalEndNormalWritten p) x
    chartB (coordTensor (actualOriginalKillingTensor H) p) z (e a) (e b)=
      2*H.normOriginalGlobalKillingSkew x a b := by
  let p := H.selectedEnd.ι x
  let e := extChartAt STModel p
  have hp : p∈e.source := mem_extChartAt_source p
  let A := H.normOriginalGlobalCutFrame x
  have ea := H.norm_original_GlobalFrame_written_exact p x hx hp a
  have eb := H.norm_original_GlobalFrame_written_exact p x hx hp b
  change chartB (coordTensor (actualOriginalKillingTensor H) p) (e p)
    (normCutWrittenFrame (H.endMap p) (H.normOriginalEndNormalWritten p) x a)
    (normCutWrittenFrame (H.endMap p) (H.normOriginalEndNormalWritten p) x b)=_
  rw [←ea,←eb,chartB_read_at_source _ _ _ hp,
    chartBackward_forward p p hp,chartBackward_forward p p hp]
  unfold ClassificationInput.normOriginalGlobalKillingSkew actualOriginalKillingTensor
  ring

theorem actual_writtenKilling_frame_rate (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ R>max H.R 1,∃ C>0,∀ x : SpaceModel,R<‖x‖→
      let p := H.selectedEnd.ι x
      let j := H.endMap p
      let N := H.normOriginalEndNormalWritten p
      let B := coordTensor (actualOriginalKillingTensor H) p
      ∀ (u : Ix3→SpaceModel), (∀ i,‖u i‖≤2) →
        let e : Ix4→SpaceTimeModel := Fin.cases (N x) (fun i=>fderiv ℝ j x (u i))
        ∀ a b,|chartB B (j x) (e a) (e b)|≤C*‖x‖^(-1-H.selectedEnd.exponent:ℝ) := by
  obtain ⟨R,hR,C,hC,_,_,_,_,P⟩ := H.norm_original_actual_Killing_common_nonzero_limit
  refine ⟨R,hR,128*C,by positivity,?_⟩
  intro x hx
  dsimp only
  let p := H.selectedEnd.ι x
  let j := H.endMap p
  let N := H.normOriginalEndNormalWritten p
  let B := coordTensor (actualOriginalKillingTensor H) p
  let A := normCutWrittenFrame j N x
  let r := ‖x‖^(-1-H.selectedEnd.exponent:ℝ)
  have hR0 : H.R<‖x‖ := ((le_max_left H.R 1).trans_lt hR).trans hx
  have L : ‖H.normOriginalKIDSkewVec x‖≤C*r :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (P x hx.le).2.2
  have raw (i j₀ : Ix4) : |chartB B (j x) (A i) (A j₀)|≤2*C*r := by
    have Lij : |H.normOriginalGlobalKillingSkew x i j₀|≤‖H.normOriginalKIDSkewVec x‖ := by
      simpa only [ClassificationInput.normOriginalKIDSkewVec,Real.norm_eq_abs] using
        ((pi_norm_le_iff_of_nonneg (norm_nonneg (H.normOriginalKIDSkewVec x))).1 le_rfl (i,j₀))
    have D := actual_writtenKilling_rawFrame_reads H x hR0 i j₀
    change chartB B (j x) (A i) (A j₀)=_ at D
    rw [D,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact (mul_le_mul_of_nonneg_left (Lij.trans L) (by norm_num)).trans_eq (by ring)
  intro u hu
  let e : Ix4→SpaceTimeModel := Fin.cases (N x) (fun i=>fderiv ℝ j x (u i))
  intro a b
  have ka : e a=∑ i,actualCutRawFrameCoordinates u a i • A i := actual_cutRawFrame_reexpand j N x u a
  have kb : e b=∑ i,actualCutRawFrameCoordinates u b i • A i := actual_cutRawFrame_reexpand j N x u b
  exact (norm_actual_covariant_bilinear_price_of_expansions (chartB B (j x)) A (e a) (e b)
    (actualCutRawFrameCoordinates u a) (actualCutRawFrameCoordinates u b) ka kb
    2 (2*C*r) (by norm_num) (actual_cutRawFrame_coefficient_price u hu a)
    (actual_cutRawFrame_coefficient_price u hu b) raw).trans_eq (by ring)

#print axioms actual_cutRawFrame_reexpand
#print axioms actual_writtenKilling_rawFrame_reads
#print axioms actual_writtenKilling_frame_rate
end
end EMClassification.Tod3.ChartCovariance

