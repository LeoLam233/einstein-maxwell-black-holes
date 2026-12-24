import integration_tod3.SpinActualNativeFrameConnection

/-! Smoothness of the actual native spatial Levi-Civita coefficients
on the same chart. The inverse h used upstairs is identified with
the inverse written frame from the same h, not an unrelated field. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter SpinCompactness
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_native_spin_h_det_unit (h : SpinRealMatrix)
    (sym : ∀ i j,h i j=h j i)
    (hp : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic h v) :
    IsUnit h.det := by
  obtain ⟨G,H⟩ := actual_spin_coframe_gram_positive h sym hp
  rw [←G,Matrix.det_mul,Matrix.det_transpose]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero H.ne' H.ne')

theorem actual_native_spin_h_inverse_same_frame (h : SpinRealMatrix)
    (sym : ∀ i j,h i j=h j i)
    (hp : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic h v) :
    h⁻¹=actualSpinFrame h*(actualSpinFrame h).transpose := by
  have H := congrArg (fun B : SpinRealMatrix=>h⁻¹*B)
    (actual_spin_dual_frame_reads_metric h sym hp).1
  rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (actual_native_spin_h_det_unit h sym hp),
    Matrix.one_mul,Matrix.mul_one] at H
  exact H.symm

theorem actual_native_spin_PartialMatrix_smooth
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpaceModel→SpinRealMatrix)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun x=>h x a b) Ω) (i a b : Ix3) :
    ContDiffOn ℝ ∞ (fun x=>actualNativeSpinPartialMatrix h i x a b) Ω := by
  change ContDiffOn ℝ ∞ (fun x=>fderiv ℝ (fun y=>h y a b) x (endUnitAxis i)) Ω
  exact ((H a b).fderiv_of_isOpen O (by simp)).clm_apply contDiffOn_const

theorem actual_native_spin_inverse_h_smooth
    (Ω : Set SpaceModel) (h : SpatialCov2) (H : ∀ i j,ContDiffOn ℝ ∞ (fun x=>h x i j) Ω)
    (sym : ∀ x∈Ω,∀ i j,h x i j=h x j i)
    (hp : ∀ x∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) (a b : Ix3) :
    ContDiffOn ℝ ∞ (fun y=>((h y)⁻¹) a b) Ω := by
  obtain ⟨_,F⟩ := actual_native_spin_frames_smooth Ω h H sym hp
  let U (i j : Ix3) := fun y=>actualSpinFrame (h y) i j
  have C : ContDiffOn ℝ ∞ (fun y=>U a 0 y*U b 0 y+
      (U a 1 y*U b 1 y+(U a 2 y*U b 2 y+0))) Ω :=
    ((F a 0).mul (F b 0)).add (((F a 1).mul (F b 1)).add
      (((F a 2).mul (F b 2)).add contDiffOn_const))
  apply C.congr
  intro y hy
  rw [actual_native_spin_h_inverse_same_frame (h y) (sym y hy) (hp y hy)]
  simp only [U,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl

theorem actual_native_spin_Gamma_smooth
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun x=>h x i j) Ω)
    (sym : ∀ x∈Ω,∀ i j,h x i j=h x j i)
    (hp : ∀ x∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) (i k j : Ix3) :
    ContDiffOn ℝ ∞ (fun y=>actualNativeSpinGamma h i y k j) Ω := by
  let V (l : Ix3) : SpaceModel→ℝ := fun y=>((h y)⁻¹) k l*
    (normCutSpatialPartial (fun z=>h z j l) y i+
     normCutSpatialPartial (fun z=>h z i l) y j-
     normCutSpatialPartial (fun z=>h z i j) y l)/2
  have S (a b c : Ix3) : ContDiffOn ℝ ∞ (fun y=>normCutSpatialPartial (fun z=>h z a b) y c) Ω :=
    actual_native_spin_PartialMatrix_smooth Ω O h H c a b
  have C (l : Ix3) : ContDiffOn ℝ ∞ (V l) Ω :=
    ((actual_native_spin_inverse_h_smooth Ω h H sym hp k l).mul
      (((S j l i).add (S i l j)).sub (S i j l))).div_const 2
  have Q := (C 0).add ((C 1).add (C 2))
  apply Q.congr
  intro y hy
  change actualNativeSpinGamma h i y k j=V 0 y+(V 1 y+V 2 y)
  rw [actualNativeSpinGamma,norm_original_true_spatial_Christoffel_axes]
  simp only [V,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl

#print axioms actual_native_spin_h_inverse_same_frame
#print axioms actual_native_spin_PartialMatrix_smooth
#print axioms actual_native_spin_Gamma_smooth
end
end EMClassification.Tod3.SpinClifford
