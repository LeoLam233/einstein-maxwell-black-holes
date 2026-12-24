import TOD4_ACTUAL_LORENTZ_HODGE_SQUARE_R5
import TOD4_WEDGE22_REAL_FRAME_BRIDGE_R2
import integration_tod3.StationaryHodgeComplex

/-! The opposite complex Hodge eigenspaces are orthogonal for the same
real metric and orientation, in the actual spacetime coordinates.
The adapted orthonormal frame may be chosen oriented without
aligning its timelike leg with the stationary vector. -/
namespace EMClassification.Tod4
open Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

def ηSpatialReflection : FourMatrix :=
  Matrix.diagonal ![(1:ℝ),-1,1,1]

theorem ηSpatialReflection_det : ηSpatialReflection.det=-1 := by
  simp [ηSpatialReflection,Matrix.det_diagonal,Fin.prod_univ_succ]

theorem ηSpatialReflection_metric :
    ηSpatialReflection.transpose*ηLorentzFour*ηSpatialReflection=ηLorentzFour := by
  unfold ηSpatialReflection ηLorentzFour Tod3.Recovery.mpChartDiagonal
  have ht : (Matrix.diagonal (![1,-1,1,1] : Ix4 → ℝ)).transpose =
      Matrix.diagonal (![1,-1,1,1] : Ix4 → ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      rfl
    · simp [Matrix.transpose_apply,hij,Ne.symm hij]
  rw [ht,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> norm_num

theorem trueLorentz_frame_oriented (g J : FourMatrix) (s : ℝ)
    (hs : s=1 ∨ s= -1) (hJ : IsUnit J.det) (hG : g=J.transpose*ηLorentzFour*J) :
    ∃ K : FourMatrix, IsUnit K.det ∧ g=K.transpose*ηLorentzFour*K ∧ 0<s*K.det := by
  have hs0 : s ≠ 0 := by rcases hs with h | h <;> simp [h]
  rcases lt_or_gt_of_ne (mul_ne_zero hs0 hJ.ne_zero) with hp | hp
  · let K := ηSpatialReflection*J
    have hDet : K.det = -J.det := by unfold K; rw [Matrix.det_mul,ηSpatialReflection_det,neg_one_mul]
    have hK : IsUnit K.det := isUnit_iff_ne_zero.mpr (hDet.symm ▸ neg_ne_zero.mpr hJ.ne_zero)
    have hm : g=K.transpose*ηLorentzFour*K := by
      unfold K
      rw [Matrix.transpose_mul]
      calc
        _ = J.transpose*(ηSpatialReflection.transpose*ηLorentzFour*ηSpatialReflection)*J := by
          rw [ηSpatialReflection_metric,←hG]
        _ = _ := by noncomm_ring
    exact ⟨K,hK,hm,by rw [hDet,mul_neg]; exact neg_pos.mpr hp⟩
  · exact ⟨J,hJ,hG,hp⟩

def complexPhysicalPair (F G : FourMatrix) : Two :=
  fun i j => (F i j:ℂ)+Complex.I*(G i j:ℂ)

theorem flatComplexMaxwell_read (E B : Fin 3 → ℝ) :
    complexPhysicalPair (orthoEM2 E B) (orthoEM2 B (fun i => -E i)) =
      selfDual (fun i => (E i:ℂ)+Complex.I*(B i:ℂ)) := by
  funext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [complexPhysicalPair,orthoEM2,selfDual,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im]

theorem complexPhysicalPair_pull (F G J : FourMatrix) :
    complexPhysicalPair (J.transpose*F*J) (J.transpose*G*J) =
      pullActualTwo (fun a b => (J a b:ℂ)) (complexPhysicalPair F G) := by
  have h₁ : Matrix.of (fun i j : Ix4 => (complexPhysicalPair F G i j).re) = F := by
    ext i j
    simp [complexPhysicalPair,Complex.mul_re]
  have h₂ : Matrix.of (fun i j : Ix4 => (complexPhysicalPair F G i j).im) = G := by
    ext i j
    simp [complexPhysicalPair,Complex.mul_im]
  funext i j
  apply Complex.ext
  · rw [actual_rank_complex_as_real_Pull,h₁]
    simp [complexPhysicalPair,Complex.mul_re]
  · rw [actual_rank_complex_as_imag_Pull,h₂]
    simp [complexPhysicalPair,Complex.mul_im]

theorem physicalSelfDual_read_from_oriented_frame
    (g F G J : FourMatrix) (s : ℝ) (hs : s=1 ∨ s= -1)
    (hJ : IsUnit J.det) (hMet : g=J.transpose*ηLorentzFour*J)
    (hOri : 0<s*J.det) (hSk : ∀ i j,F i j= -F j i)
    (hG : physicalPointDual g F s=G) :
    ∃ e : Electric, complexPhysicalPair F G =
      pullActualTwo (fun a b => (J a b:ℂ)) (selfDual e) := by
  let Q := J⁻¹
  let F₀ := Q.transpose*F*Q
  have hQJ : Q*J = 1 := Matrix.nonsing_inv_mul J hJ
  have hQJt : J.transpose*Q.transpose = 1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose hQJ
  have hForm : F = J.transpose*F₀*J := by
    calc
      _ = (J.transpose*Q.transpose)*F*(Q*J) := by rw [hQJt,hQJ,one_mul,mul_one]
      _ = _ := by unfold F₀; noncomm_ring
  have hFt : F.transpose = -F := by
    ext i j
    exact hSk j i
  have hF₀t : F₀.transpose = -F₀ := by
    unfold F₀
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hFt]
    noncomm_ring
  have hF₀ (i j : Ix4) : F₀ i j = -F₀ j i :=
    congrArg (fun A : FourMatrix => A j i) hF₀t
  have hη : ηLorentzFour.det < 0 := by rw [ηLorentzFour_det]; norm_num
  have hg : g.det < 0 := by
    rw [hMet]
    exact lorentzMetric_det_negative _ _ hη hJ.ne_zero
  let e : Fin 3 → ℝ := ![F₀ 0 1,F₀ 0 2,F₀ 0 3]
  let b : Fin 3 → ℝ := ![F₀ 2 3,F₀ 3 1,F₀ 1 2]
  have he : F₀ = orthoEM2 e b := orthoEM2_general_skew F₀ hF₀
  have hDual := physicalPointDual_covariant ηLorentzFour g F₀ F J s 1 hs (Or.inl rfl) hη hg
    hMet hForm (by simpa only [mul_one] using hOri)
  rw [hG,he,actualHodge_flat_electric_magnetic,one_smul] at hDual
  have hOther : F = J.transpose*orthoEM2 e b*J := hForm.trans (congrArg (fun W => J.transpose*W*J) he)
  refine ⟨fun i => (e i:ℂ)+Complex.I*(b i:ℂ), ?_⟩
  rw [hDual,hOther,complexPhysicalPair_pull,flatComplexMaxwell_read]

theorem conjugate_pull_realFrame (J : FourMatrix) (A : Two) :
    (fun i j => star (pullActualTwo (fun a b => (J a b : ℂ)) A i j)) =
      pullActualTwo (fun a b => (J a b : ℂ)) (fun i j => star (A i j)) := by
  funext i j
  simp [pullActualTwo]

theorem conjugate_selfDual_is_anti (e : Electric) :
    (fun i j => star (selfDual e i j)) = antiSelfDual (fun i => star (e i)) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [selfDual,antiSelfDual]

theorem physicalOppositeWedge_from_frame
    (g F G P Q J : FourMatrix) (s : ℝ) (hs : s=1 ∨ s= -1)
    (hJ : IsUnit J.det) (hMet : g=J.transpose*ηLorentzFour*J)
    (hF : ∀ i j,F i j= -F j i) (hP : ∀ i j,P i j= -P j i)
    (hG : physicalPointDual g F s=G) (hQ : physicalPointDual g P s=Q) :
    wedge22 (fun i j => star (complexPhysicalPair F G i j)) (complexPhysicalPair P Q) = 0 := by
  obtain ⟨K,hK,hMetK,hOri⟩ := trueLorentz_frame_oriented g J s hs hJ hMet
  obtain ⟨e,he⟩ := physicalSelfDual_read_from_oriented_frame g F G K s hs hK hMetK hOri hF hG
  obtain ⟨b,hb⟩ := physicalSelfDual_read_from_oriented_frame g P Q K s hs hK hMetK hOri hP hQ
  rw [he,hb,conjugate_pull_realFrame,conjugate_selfDual_is_anti]
  exact original_opposite_eigenspaces_transport _ _ _

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.trueLorentz_frame_oriented
#print axioms EMClassification.Tod4.physicalSelfDual_read_from_oriented_frame
#print axioms EMClassification.Tod4.physicalOppositeWedge_from_frame