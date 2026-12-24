import TOD6_OTHER_END_ACTUAL_PERSISTENT_EXACT_CORNER_SAME_FIELDS_AND_HESSIANS_R2
import TOD6_OTHER_END_ACTUAL_CORNER_SIGNED_NATIVE_NORMAL_SLOTS_R2
import TOD6_OTHER_END_ACTUAL_SAME_NATIVE_SIGNED_HESSIAN_FROM_TG_R3
import TOD6_OTHER_END_ACTUAL_FAR_SAME_CORNER_ALL_ROWS_AND_EXACT_NORMALS_R8
import TOD6_OTHER_END_ACTUAL_SAME_CORNER_SIGNED_CUT_DIFFERENTIALS_R2
import TOD6_OTHER_END_ACTUAL_PULL_SUPPLIED_TWO_SIGNED_GERMS_R3

open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- The original corner label supplies both actual end-cut inequalities
and two fixed-frame opposite rows from that very same null pair. -/
theorem OriginalKIDEndContext.other_end_actual_persistent_far_corner_cut_signs_physical_Hessian_and_all_rows
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (hS : s=1 ∨ s= -1) :
    ∃ R : ℝ, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      l.point = Q.selectedEnd.ι x → l.point ∈ Q.raw.HplusClosed → l.point ∈ Q.raw.HminusClosed →
      let p := Q.selectedEnd.ι x
      let J := mfderiv CutModel STModel Q.selectedEnd.ι x
      let G := Q.actualOtherEndNativeFrameMetric x
      let L := Q.actualOtherEndNativeKillingSkewMatrix x
      let Lstar := physicalPointDual G L s
      ∃ W₀ side : Set M, ∃ f g : SpaceModel → ℝ, ∃ v w : SpaceModel, ∃ c d a b : ℝ,
        let k : Ix4 → ℝ := Fin.cases (1:ℝ) (fun i : Ix3 => v i)
        let m : Ix4 → ℝ := Fin.cases (1:ℝ) (fun i : Ix3 => w i)
        IsOpen W₀ ∧ p ∈ W₀ ∧ IsOpen side ∧ p ∈ closure side ∧ side ⊆ Q.raw.outside ∧ l.germ = 𝓝[side] p ∧ (∀ q ∈ W₀, side ∈ originalExteriorSideLabels Q.raw.outside q) ∧
        f x = 0 ∧ g x = 0 ∧ ContDiffAt ℝ ∞ f x ∧ ContDiffAt ℝ ∞ g x ∧
        (∀ᶠ y in 𝓝 x, Q.selectedEnd.ι y ∈ side ↔ 0 < f y ∧ 0 < g y) ∧
        0 < c ∧ 0 < d ∧ v ≠ w ∧
        (∀ u : SpaceModel, fderiv ℝ f x u = c * Q.raw.g p (J (-v)) (J u)) ∧
        (∀ u : SpaceModel, fderiv ℝ g x u = d * Q.raw.g p (J w) (J u)) ∧
        Q.raw.g p (J v) (J v) = 1 ∧ Q.raw.g p (J w) (J w) = 1 ∧
        (∀ u v : SpaceModel, fderiv ℝ f x u = 0 → fderiv ℝ f x v = 0 →
          fderiv ℝ (fderiv ℝ f) x u v - fderiv ℝ f x (normCutIntrinsicGamma Q.endMetric x u v) =
            endMatrixPair (Q.endSecond x) u v * c) ∧
        (∀ u v : SpaceModel, fderiv ℝ g x u = 0 → fderiv ℝ g x v = 0 →
          fderiv ℝ (fderiv ℝ g) x u v - fderiv ℝ g x (normCutIntrinsicGamma Q.endMetric x u v) =
            endMatrixPair (Q.endSecond x) u v * (-d)) ∧
        (∀ j, ∑ i, k i*L i j = a*(∑ i, k i*G i j)) ∧
        (∀ j, ∑ i, m i*L i j = (-a)*(∑ i, m i*G i j)) ∧
        (∀ j, ∑ i, k i*Lstar i j = b*(∑ i, k i*G i j)) ∧
        (∀ j, ∑ i, m i*Lstar i j = (-b)*(∑ i, m i*G i j)) ∧
        (∑ i, Q.normOriginalKIDValueVec x i*k i) = 0 ∧
        (∑ i, Q.normOriginalKIDValueVec x i*m i) = 0 := by
  obtain ⟨R,hR⟩ := Q.other_end_actual_far_same_corner_produces_all_rows_and_same_physical_normals s hS
  obtain ⟨RG,_,hGauss⟩ := Q.other_end_actual_same_native_signed_hessian_from_TG
  refine ⟨max (max R Q.selectedEnd.R₀) RG,?_⟩
  intro x hx l hX hP hM p J G L Lstar
  have hR' : R < ‖x‖ := ((le_max_left R Q.selectedEnd.R₀).trans (le_max_left (max R Q.selectedEnd.R₀) RG)).trans_lt hx
  have hTail : Q.selectedEnd.R₀ < ‖x‖ := ((le_max_right R Q.selectedEnd.R₀).trans (le_max_left (max R Q.selectedEnd.R₀) RG)).trans_lt hx
  have hFarG : RG < ‖x‖ := (le_max_right _ _).trans_lt hx
  obtain ⟨D,hW,W₀,side,F,U,hW₀,hpW₀,hO,hC,hSub,hSide,hPers,hF,hU,hCF,hCU,hDF,hDU,hSign,hTF,hTU,hK⟩ :=
    Q.other_end_actual_persistent_exact_corner_same_ambient_fields_and_Hessians x l hX hP hM
  have hMixed := Q.other_end_actual_Killing_form_no_mixed_on_supplied_same_lip p D hK
  obtain ⟨v,w,c,d,a,b,hc,hd,hNeg,hPos,hVW,hv,hw,hLv,hLw,hSv,hSw,hTv,hTw⟩ :=
    hR x hR' D hW hMixed
  let j := (extChartAt STModel p) ∘ Q.selectedEnd.ι
  obtain ⟨hf,hg,hCf,hCg,hDf,hDg,hRead⟩ := Q.raw.actual_original_corner_marked_cut_pull_same_signed_pair
    Q.selectedEnd x hTail side F U hF hU hCF hCU hSign
  have hDf' := hDf.trans (congrArg (fun d => d.comp (fderiv ℝ j x)) hDF)
  have hDg' := hDg.trans (congrArg (fun d => d.comp (fderiv ℝ j x)) hDU)
  obtain ⟨hD₁,hD₂⟩ := Q.raw.other_end_actual_same_corner_signed_cut_differentials
    Q.selectedEnd x v w hTail c d D (F ∘ j) (U ∘ j) hNeg hPos hDf' hDg'
  let N := Q.normOriginalEndNormalWritten p x
  have hN : N = chartForward p p (Q.selectedEnd.normal x) := rfl
  obtain ⟨hNF,hNG⟩ := Q.raw.other_end_actual_corner_signed_normal_slots_exact
    Q.selectedEnd x v w hTail c d D hNeg hPos
  have hNF' : fderiv ℝ F (extChartAt STModel p p) N = c := by
    rw [hDF,hN]
    exact hNF
  have hNG' : fderiv ℝ U (extChartAt STModel p p) N = -d := by
    rw [hDU,hN]
    exact hNG
  have hFH (i k : SpaceModel) (hi : fderiv ℝ (F ∘ j) x i = 0)
      (hk : fderiv ℝ (F ∘ j) x k = 0) :
      fderiv ℝ (fderiv ℝ (F ∘ j)) x i k - fderiv ℝ (F ∘ j) x (normCutIntrinsicGamma Q.endMetric x i k) =
        endMatrixPair (Q.endSecond x) i k * c := by
    have hChain : fderiv ℝ (F ∘ j) x = (fderiv ℝ F (extChartAt STModel p p)).comp (fderiv ℝ j x) := hDf
    have hker (q : SpaceModel) (hq : fderiv ℝ (F ∘ j) x q = 0) :
        fderiv ℝ F (extChartAt STModel p p) (fderiv ℝ j x q) = 0 :=
      (congrArg (fun A : SpaceModel →L[ℝ] ℝ => A q) hChain).symm.trans hq
    have hT := hTF (fderiv ℝ j x i) (fderiv ℝ j x k) (hker i hi) (hker k hk)
    have h := hGauss x hFarG F i k (hCF.of_le (by simp)) hT
    change fderiv ℝ (fderiv ℝ (F ∘ j)) x i k - fderiv ℝ (F ∘ j) x
      (normCutIntrinsicGamma Q.endMetric x i k) =
        endMatrixPair (Q.endSecond x) i k * fderiv ℝ F (extChartAt STModel p p) N at h
    rwa [hNF'] at h
  have hUH (i k : SpaceModel) (hi : fderiv ℝ (U ∘ j) x i = 0)
      (hk : fderiv ℝ (U ∘ j) x k = 0) :
      fderiv ℝ (fderiv ℝ (U ∘ j)) x i k - fderiv ℝ (U ∘ j) x (normCutIntrinsicGamma Q.endMetric x i k) =
        endMatrixPair (Q.endSecond x) i k * (-d) := by
    have hChain : fderiv ℝ (U ∘ j) x = (fderiv ℝ U (extChartAt STModel p p)).comp (fderiv ℝ j x) := hDg
    have hker (q : SpaceModel) (hq : fderiv ℝ (U ∘ j) x q = 0) :
        fderiv ℝ U (extChartAt STModel p p) (fderiv ℝ j x q) = 0 :=
      (congrArg (fun A : SpaceModel →L[ℝ] ℝ => A q) hChain).symm.trans hq
    have hT := hTU (fderiv ℝ j x i) (fderiv ℝ j x k) (hker i hi) (hker k hk)
    have h := hGauss x hFarG U i k (hCU.of_le (by simp)) hT
    change fderiv ℝ (fderiv ℝ (U ∘ j)) x i k - fderiv ℝ (U ∘ j) x
      (normCutIntrinsicGamma Q.endMetric x i k) =
        endMatrixPair (Q.endSecond x) i k * fderiv ℝ U (extChartAt STModel p p) N at h
    rwa [hNG'] at h
  exact ⟨W₀,side,F ∘ j,U ∘ j,v,w,c,d,a,b,hW₀,hpW₀,hO,hC,hSub,hSide,hPers,hf,hg,hCf,hCg,hRead,hc,hd,hVW,
    hD₁,hD₂,hv,hw,hFH,hUH,hLv,hLw,hSv,hSw,hTv,hTw⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_persistent_far_corner_cut_signs_physical_Hessian_and_all_rows