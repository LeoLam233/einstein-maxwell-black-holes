import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2
import TOD4_ORTHO_MAXWELL_WEDGE_R2
import TOD4_LEVI_TABLE_R3
import integration_tod3.PhysicalMPHodge
import NULL_AREA_ACTUAL_VOLUME_NEGATIVE_R3

/-! The signed physical Hodge squares to minus the identity on real
two-forms of the original Lorentz metric, in arbitrary real written
coordinates. The two form convention is checked on the same fixed
positive orthonormal frame used in the source wedges. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology BigOperators
open Tod3.Recovery LeviTable
noncomputable section

def ηLorentzFour : FourMatrix := mpChartDiagonal 1 (0 : SpaceTimeModel)

theorem ηLorentzFour_det : ηLorentzFour.det = -1 := by
  simp [ηLorentzFour, mpChartDiagonal,Matrix.det_diagonal,Fin.prod_univ_succ]

set_option maxHeartbeats 1400000 in
set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySeqFocus false in
theorem actualHodge_flat_electric_magnetic
    (E B : Fin 3 → ℝ) (s : ℝ) :
    physicalPointDual ηLorentzFour (orthoEM2 E B) s =
      s • orthoEM2 B (fun i => -E i) := by
  let x : SpaceTimeModel := 0
  let G : Cov2 := mpChartDiagonal 1
  let F : Cov2 := fun _ => orthoEM2 E B
  ext i j
  change physicalPointDual (G x) (F x) s i j = _
  rw [physicalPointDual_eq_coord, Matrix.smul_apply,smul_eq_mul]
  unfold hodgeTwo
  change s * ((Real.sqrt (-(mpChartDiagonal 1 x).det)/2) * _) = _
  rw [mp_coordinate_sqrt_det 1 (by norm_num)]
  let d : Ix4 → ℝ := ![-(1:ℝ)^2,(1:ℝ)⁻¹^2,(1:ℝ)⁻¹^2,(1:ℝ)⁻¹^2]
  have hi : (G x)⁻¹ = Matrix.diagonal d := mp_chart_exact_inverse 1 (by norm_num) x
  have hR : raiseTwo G F x = (fun a b => d a * d b * F x a b) := by
    ext a b
    exact actual_diagonal_raiseTwo (g:=G) (F:=F) (x:=x) hi a b
  change s * (((1:ℝ)^2/2) * ∑ a, ∑ b, leviCivita i j a b * raiseTwo G F x a b) = _
  rw [hR]
  congr 1
  fin_cases i <;> fin_cases j <;>
    norm_num [d,F,orthoEM2,Fin.sum_univ_succ,eps_eq01,eps_eq02,eps_eq03,eps_eq12,eps_eq13,eps_eq23,
      eps0123,eps0132,eps0213,eps0231,eps0312,eps0321,eps1023,eps1032,eps1203,eps1230,eps1302,eps1320,
      eps2013,eps2031,eps2103,eps2130,eps2301,eps2310,eps3012,eps3021,eps3102,eps3120,eps3201,eps3210] <;>
      first | exact Or.inl True.intro | ring

theorem orthoEM2_general_skew (F : FourMatrix) (h : ∀ i j, F i j = -F j i) :
    F = orthoEM2 ![F 0 1,F 0 2,F 0 3] ![F 2 3,F 3 1,F 1 2] := by
  have hd (i : Ix4) : F i i = 0 := by linarith only [h i i]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [orthoEM2,hd,h 1 0,h 2 0,h 3 0,h 2 1,h 1 3,h 3 2]

theorem orthoEM2_times (s : ℝ) (E B : Fin 3 → ℝ) :
    s • orthoEM2 E B = orthoEM2 (fun i => s*E i) (fun i => s*B i) := by
  ext i j
  change s * orthoEM2 E B i j = _
  fin_cases i <;> fin_cases j <;> simp [orthoEM2, mul_neg]

theorem physicalPointDual_square_flat
    (F : FourMatrix) (hF : ∀ i j, F i j = -F j i)
    (s : ℝ) (hS : s = 1 ∨ s = -1) :
    physicalPointDual ηLorentzFour (physicalPointDual ηLorentzFour F s) s = -F := by
  rw [orthoEM2_general_skew F hF,actualHodge_flat_electric_magnetic,orthoEM2_times,
    actualHodge_flat_electric_magnetic,orthoEM2_times]
  ext i j
  rw [Matrix.neg_apply]
  rcases hS with h | h <;> fin_cases i <;> fin_cases j <;> simp [orthoEM2,h]

theorem physicalPointDual_square_in_real_frame
    (g F J : FourMatrix) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hJ : IsUnit J.det) (hMet : g = J.transpose*ηLorentzFour*J)
    (hSkew : ∀ i j, F i j = -F j i) :
    physicalPointDual g (physicalPointDual g F s) s = -F := by
  let Q := J⁻¹
  let F₀ := Q.transpose*F*Q
  have hQJ : Q*J = 1 := Matrix.nonsing_inv_mul J hJ
  have hQJt : J.transpose*Q.transpose = 1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose hQJ
  have hForm : F = J.transpose*F₀*J := by
    calc
      _ = (J.transpose*Q.transpose)*F*(Q*J) := by rw [hQJt,hQJ,one_mul,mul_one]
      _ = _ := by unfold F₀; noncomm_ring
  have hF0t : F.transpose = -F := by
    ext i j
    exact hSkew j i
  have hF₀t : F₀.transpose = -F₀ := by
    unfold F₀
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hF0t]
    noncomm_ring
  have hF₀ (i j : Ix4) : F₀ i j = -F₀ j i :=
    congrArg (fun A : FourMatrix => A j i) hF₀t
  have hη : ηLorentzFour.det < 0 := by rw [ηLorentzFour_det]; norm_num
  have hg : g.det < 0 := by
    rw [hMet]
    exact lorentzMetric_det_negative _ _ hη hJ.ne_zero
  have hOrient : ∃ b : ℝ, (b = 1 ∨ b = -1) ∧ 0 < s*b*J.det := by
    rcases lt_or_gt_of_ne hJ.ne_zero with h | h
    · refine ⟨-s, ?_, ?_⟩
      · rcases hs with h' | h' <;> simp [h']
      · rcases hs with h' | h' <;> simpa [h'] using neg_pos.mpr h
    · refine ⟨s, hs, ?_⟩
      rcases hs with h' | h' <;> simpa [h'] using h
  obtain ⟨b,hb,hOri⟩ := hOrient
  have hFirst := physicalPointDual_covariant ηLorentzFour g F₀ F J s b
    hs hb hη hg hMet hForm hOri
  have hSecond := physicalPointDual_covariant ηLorentzFour g
    (physicalPointDual ηLorentzFour F₀ b) (physicalPointDual g F s)
    J s b hs hb hη hg hMet hFirst hOri
  rw [hSecond,physicalPointDual_square_flat F₀ hF₀ b hb]
  simp only [Matrix.mul_neg,Matrix.neg_mul,←hForm]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHodge_flat_electric_magnetic
#print axioms EMClassification.Tod4.physicalPointDual_square_flat
#print axioms EMClassification.Tod4.physicalPointDual_square_in_real_frame