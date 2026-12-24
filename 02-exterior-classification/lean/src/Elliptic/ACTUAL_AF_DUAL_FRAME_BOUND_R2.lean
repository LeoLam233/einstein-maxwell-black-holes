import TOD4_ACTUAL_LORENTZ_HODGE_SQUARE_R5
import TOD2_NORM_PHYSICAL_FRAME_TRACE_R5

/-! Passing from the original field to its actual selected dual
costs nothing in the same physical orthonormal frame, regardless
of the frame's handedness. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology BigOperators Matrix
noncomputable section

theorem normDFrame_is_etaLorentz : normDFrame = ηLorentzFour := by
  unfold normDFrame ηLorentzFour Tod3.Recovery.mpChartDiagonal
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> norm_num [normFrameSign]

theorem physicalPointDual_flat_bound
    (F : FourMatrix) (s W : ℝ) (hs : s=1 ∨ s= -1)
    (hF : ∀ i j,F i j = -F j i) (hW : 0 ≤ W)
    (hBound : ∀ i j, |F i j| ≤ W) (i j : Ix4) :
    |physicalPointDual ηLorentzFour F s i j| ≤ W := by
  let E : Ix3 → ℝ := ![F 0 1,F 0 2,F 0 3]
  let B : Ix3 → ℝ := ![F 2 3,F 3 1,F 1 2]
  have hF₀ : F = orthoEM2 E B := orthoEM2_general_skew F hF
  rw [hF₀,actualHodge_flat_electric_magnetic]
  change |s*orthoEM2 B (fun a => -E a) i j| ≤ W
  have hs0 : |s|=1 := by rcases hs with h | h <;> simp [h]
  rw [abs_mul,hs0,one_mul]
  fin_cases i <;> fin_cases j <;> simp [orthoEM2,E,B,hW,hBound]

theorem physicalPointDual_in_same_frame_bound
    (g F P : FourMatrix) (s W : ℝ) (hs : s=1 ∨ s= -1)
    (hg : g.det < 0) (hF : ∀ i j,F i j = -F j i) (hW : 0 ≤ W)
    (hG : normFramePullMat P g = normDFrame)
    (hBound : ∀ i j, |normFramePullMat P F i j| ≤ W) (i j : Ix4) :
    |normFramePullMat P (physicalPointDual g F s) i j| ≤ W := by
  let J := P.transpose
  let A := normFramePullMat P F
  have hD : normDFrame.det=-1 := normDFrame_is_etaLorentz ▸ ηLorentzFour_det
  have hj : J.det ≠ 0 := by
    rw [show J.det=P.det from Matrix.det_transpose P]
    intro hz
    have hh := congrArg Matrix.det hG
    simp only [normFramePullMat,Matrix.det_mul,hz,zero_mul,hD] at hh
    norm_num at hh
  have hMet : ηLorentzFour=J.transpose*g*J := by
    simpa only [J,Matrix.transpose_transpose,normDFrame_is_etaLorentz,normFramePullMat] using hG.symm
  have hA : A=J.transpose*F*J := by simp only [A,J,normFramePullMat,Matrix.transpose_transpose]
  have hEta : ηLorentzFour.det < 0 := by rw [ηLorentzFour_det]; norm_num
  obtain ⟨r,hr,hOri⟩ : ∃ r : ℝ, (r=1 ∨ r= -1) ∧ 0 < r*s*J.det := by
    rcases lt_or_gt_of_ne hj with h | h
    · refine ⟨-s,?_,?_⟩
      · rcases hs with hs' | hs' <;> simp [hs']
      · rcases hs with hs' | hs' <;> simpa [hs'] using neg_pos.mpr h
    · refine ⟨s,hs,?_⟩
      rcases hs with hs' | hs' <;> simpa [hs'] using h
  have hstar := physicalPointDual_covariant g ηLorentzFour F A J r s hr hs hg hEta hMet hA hOri
  have hSkew : ∀ k l, A k l= -A l k := by
    have hFt : F.transpose = -F := by ext k l; exact hF l k
    have hAt : A.transpose = -A := by
      rw [hA,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hFt]
      simp [J,neg_mul,mul_neg,mul_assoc]
    intro k l
    exact congrArg (fun a : FourMatrix => a l k) hAt
  have hRead : physicalPointDual ηLorentzFour A r =
      normFramePullMat P (physicalPointDual g F s) := by
    simpa only [J,Matrix.transpose_transpose,normFramePullMat] using hstar
  rw [←hRead]
  exact physicalPointDual_flat_bound A r W hr hSkew hW hBound i j

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

theorem actualOrientedDual_orthonormal_bound
    {D : Set M} (o : ActualOrientationOn D) (g F : MetricField M)
    (Lg : LorentzSignature g) (hAlt : IsAlternating F)
    (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target)
    (hD : (extChartAt STModel p).symm x ∈ D)
    (e : Ix4 → SpaceTimeModel) (W : ℝ) (hW : 0 ≤ W)
    (hOrth : ∀ i j,chartB (coordTensor g p) x (e i) (e j)=normDFrame i j)
    (hBound : ∀ i j,|chartB (coordTensor F p) x (e i) (e j)| ≤ W) (i j : Ix4) :
    |chartB (coordTensor (actualOrientedDual o g F) p) x (e i) (e j)| ≤ W := by
  let s := o.sign p x
  let P := normFrameRows e
  have hF : coordTensor (actualOrientedDual o g F) p x =
      physicalPointDual (coordTensor g p x) (coordTensor F p x) s := by
    ext i j
    rw [physicalPointDual_eq_coord]
    exact actualOrientedDual_chart_receipt o g F Lg p x hx hD i j
  have hB (a b : Ix4) : |normFramePullMat P (coordTensor F p x) a b| ≤ W := by
    rw [norm_frame_pull_reads_actual_cov]
    exact hBound a b
  rw [←norm_frame_pull_reads_actual_cov,hF]
  exact physicalPointDual_in_same_frame_bound _ _ _ s W (o.sign_unit p x hx hD)
    (actualWritten_lorentz_det_negative g Lg p hx) (fun a b => coordTensor_skew F hAlt p x a b)
    hW (norm_frame_gram_from_actual_ortho _ _ e hOrth) hB i j

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.normDFrame_is_etaLorentz
#print axioms EMClassification.Tod4.physicalPointDual_flat_bound
#print axioms EMClassification.Tod4.physicalPointDual_in_same_frame_bound
#print axioms EMClassification.Tod4.actualOrientedDual_orthonormal_bound