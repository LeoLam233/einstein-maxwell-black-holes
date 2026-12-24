import TOD6_OTHER_END_ACTUAL_DUAL_CORNER_EIGENVALUES_NEGATIVE_OF_ACTUAL_SECOND_NORMAL_PRESSURE
import TOD6_OTHER_END_ACTUAL_FAR_CORNER_SIGNED_CUT_WITH_ALL_NATIVE_ROWS_R6
import TOD6_OTHER_END_ACTUAL_SIDE_UNIT_NORMALS_ALL_INTRINSIC_PAIRING_R4
import TOD6_OTHER_END_ACTUAL_NATIVE_BLOCK_INV_SYMM_AND_METRIC_READ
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

/-- One marked nondegenerate corner supplies two distinct actual spatial
light directions and a genuine inward side normal. The four null rows use
the actual base/dual eigenvalues evaluated on that normal with fixed signs. -/
theorem OriginalKIDEndContext.other_end_actual_one_spatial_corner_pair_has_genuine_pressure_eigenvalue_rows
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (hs : s=1 ∨ s= -1) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      l.point = Q.selectedEnd.ι x → l.point ∈ Q.raw.HplusClosed → l.point ∈ Q.raw.HminusClosed →
      ∃ v w : SpaceModel,
        let p := Q.selectedEnd.ι x
        let J := mfderiv CutModel STModel Q.selectedEnd.ι x
        let G := Q.actualOtherEndNativeFrameMetric x
        let L := Q.actualOtherEndNativeKillingSkewMatrix x
        let D := physicalPointDual G L s
        let k : Ix4 → ℝ := Fin.cases (1:ℝ) (fun i : Ix3 => v i)
        let m : Ix4 → ℝ := Fin.cases (1:ℝ) (fun i : Ix3 => w i)
        let f := endMatrixPair (Q.endMetric x) (Q.otherEndNativeRealRaisedField s false x) w
        let g := endMatrixPair (Q.endMetric x) (Q.otherEndNativeRealRaisedField s true x) w
        Q.raw.g p (J v) (J v) = 1 ∧ Q.raw.g p (J w) (J w) = 1 ∧ v ≠ w ∧
        OtherEndExactWrittenSideUnitNormalAt Q.selectedEnd.ι x l.germ (Q.endMetric x) w ∧
        (∀ j, ∑ i, k i*L i j = (-f)*(∑ i, k i*G i j)) ∧
        (∀ j, ∑ i, m i*L i j = f*(∑ i, m i*G i j)) ∧
        (∀ j, ∑ i, k i*D i j = (-g)*(∑ i, k i*G i j)) ∧
        (∀ j, ∑ i, m i*D i j = g*(∑ i, m i*G i j)) ∧
        (∑ i, Q.normOriginalKIDValueVec x i*k i) = 0 ∧
        (∑ i, Q.normOriginalKIDValueVec x i*m i) = 0 := by
  obtain ⟨R,hR⟩ := Q.other_end_actual_same_far_corner_cut_signs_and_all_native_rows s hs
  obtain ⟨c,hc,hC⟩ := Q.other_end_actual_native_block_symm_inv_and_metric_read
  refine ⟨max R c,hc.trans (le_max_right _ _),?_⟩
  intro x hx l he hP hM
  obtain ⟨A,f,g,v,w,d,t,a,b,_,_,_,hSide,hf0,hg0,hf,hg,hSign,hd,ht,hvw,hF,hG,hv,hw,
    h1,h2,h3,h4,hT,hT'⟩ := hR x ((le_max_left R c).trans_lt hx) l he hP hM
  obtain ⟨hB,hDet,hSym,hMet⟩ := hC x ((le_max_right R c).trans_lt hx)
  let p := Q.selectedEnd.ι x
  let J := mfderiv CutModel STModel Q.selectedEnd.ι x
  have hMetr (u z : SpaceModel) : endMatrixPair (Q.endMetric x) u z = Q.raw.g p (J u) (J z) :=
    (hMet u z).trans (Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric Q.selectedEnd x u z)
  have hw' := (hMetr w w).trans hw
  have hFv : fderiv ℝ f x ≠ 0 := by
    intro h
    have hN := hF v
    have hj : J (-v) = -J v := map_neg (mfderiv CutModel STModel Q.selectedEnd.ι x) v
    change fderiv ℝ f x v = d*Q.raw.g p (J (-v)) (J v) at hN
    rw [h,_root_.zero_apply,hj,map_neg,neg_apply,hv] at hN
    linarith
  have hGW (u : SpaceModel) : fderiv ℝ g x u = t*endMatrixPair (Q.endMetric x) u w := by
    rw [hG,hMetr,actualMetric_symmetry Q.raw.g Q.raw.lorentz]
  have hReal : OtherEndExactWrittenSideUnitNormalAt Q.selectedEnd.ι x l.germ (Q.endMetric x) w :=
    ⟨A,g,f,t,hSide.symm,hSign.mono (fun _ hy => hy.trans and_comm),hg0,hf0,
      hg.differentiableAt (by simp),hf.differentiableAt (by simp),hFv,ht,hw',hGW⟩
  obtain ⟨hBase,hDual⟩ := Q.other_end_actual_both_corner_eigenvalues_match_signed_same_normal_pairings
    x s a b v w hB hDet hSym h1 h2 h3 h4
  refine ⟨v,w,hv,hw,hvw,hReal,?_,?_,?_,?_,hT,hT'⟩
  · rw [hBase,neg_neg]; exact h1
  · rw [hBase]; exact h2
  · rw [hDual,neg_neg]; exact h3
  · rw [hDual]; exact h4

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_one_spatial_corner_pair_has_genuine_pressure_eigenvalue_rows
