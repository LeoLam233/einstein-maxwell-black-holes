import TOD4_HODGE_ONE_EXPANSION_R4
import TOD4_WEDGE_STRESS_ON_VECTORS_R2
import TOD4_MAXWELL_WEDGE_REAL_IMAG_R3
import TOD4_LORENTZ_HODGE_SQUARE_R6

/-! Local C30R wedge reads 2 emStress(T,·) in arbitrary triple slots
of the time-first physical Lorentz orthonormal frame. -/
namespace EMClassification.Tod4
open Tod3.Recovery Tod3.StationaryTransform LeviTable
open scoped BigOperators Matrix
noncomputable section

def ricciCovectorFromStress (S : FourMatrix) (T : RealFrameSlots) : RealFrameSlots :=
  (2:ℝ) • (S.transpose *ᵥ T)

theorem ηLorentzFour_eq_diagonal :
    ηLorentzFour = Matrix.diagonal lorentzDiagonal := by
  unfold ηLorentzFour mpChartDiagonal
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> norm_num [lorentzDiagonal]

theorem ηLorentzFour_inv_diagonal :
    ηLorentzFour⁻¹ = Matrix.diagonal lorentzDiagonal := by
  change (mpChartDiagonal 1 (0 : SpaceTimeModel))⁻¹ = _
  rw [mp_chart_exact_inverse 1 (by norm_num) 0]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> norm_num [lorentzDiagonal]

theorem physicalFrameVector_diagonal (d T : RealFrameSlots) (i : Ix4) :
    (Matrix.diagonal d *ᵥ T) i = d i*T i := by
  classical
  unfold Matrix.mulVec dotProduct
  simp [Matrix.diagonal_apply,ite_mul]

theorem orthoPointStress_reads_sameStress (E B : Fin 3 → ℝ) (i j : Ix4) :
    emStressPointMatrix ηLorentzFour (orthoEM2 E B) i j = orthoEMStress E B i j := by
  let x : SpaceTimeModel := 0
  let g : Cov2 := fun _ => ηLorentzFour
  let F : Cov2 := fun _ => orthoEM2 E B
  change emStressPointMatrix (g x) (F x) i j = _
  rw [emStressPointMatrix_is_actual]
  have hq : (g x)⁻¹ = Matrix.diagonal lorentzDiagonal := ηLorentzFour_inv_diagonal
  have hr (a b : Ix4) : raiseTwo g F x a b =
      lorentzDiagonal a * lorentzDiagonal b * F x a b :=
    actual_diagonal_raiseTwo (g:=g) (F:=F) (x:=x) hq a b
  have hg (a b : Ix4) : g x a b = if a=b then lorentzDiagonal a else 0 := by
    change ηLorentzFour a b = _
    rw [ηLorentzFour_eq_diagonal]
    exact Matrix.diagonal_apply _ _ _
  have hs : (∑ a : Ix4, ∑ b : Ix4, F x a b * raiseTwo g F x a b) =
      ∑ a : Ix4, ∑ b : Ix4, lorentzDiagonal a * lorentzDiagonal b * (F x a b)^2 := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [hr]
    ring
  unfold emStress orthoEMStress
  rw [hs,hg,hq]
  simp only [Matrix.diagonal_apply,mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  congr 1
  apply Finset.sum_congr rfl; intro a _
  change F x i a*lorentzDiagonal a*F x j a = lorentzDiagonal a*F x i a*F x j a
  ring

theorem orthoRicciCovector_read (E B : Fin 3 → ℝ) (T : RealFrameSlots) (a : Ix4) :
    ricciCovectorFromStress (emStressPointMatrix ηLorentzFour (orthoEM2 E B)) T a =
      orthoRicciOne E B T a := by
  change 2*(∑ b : Ix4, emStressPointMatrix ηLorentzFour (orthoEM2 E B) b a*T b) =
    2*(∑ b : Ix4, T b*orthoEMStress E B b a)
  apply congrArg (fun v : ℝ => 2*v)
  apply Finset.sum_congr rfl
  intro b _
  rw [orthoPointStress_reads_sameStress,mul_comm]

theorem orthoForm_is_skew (E B : Fin 3 → ℝ) (a b : Ix4) :
    orthoEM2 E B a b = -orthoEM2 E B b a := by
  fin_cases a <;> fin_cases b <;> simp [orthoEM2]

theorem orthoFrameWedgeImag_read (E B : Fin 3 → ℝ) (T : RealFrameSlots) (i j k : Ix4) :
    frameMaxwellWedgeImag (orthoEM2 E B) (orthoEM2 B (fun b => -E b)) T
        (frameUnit i) (frameUnit j) (frameUnit k) = (orthoWedgeStress E B T i j k).im := by
  change _ = (complexOriginalWedge T (orthoEM2 E B) (orthoEM2 B (fun b => -E b)) i j k).im
  rw [(actualMaxwellWedge_parts T (orthoEM2 E B) (orthoEM2 B (fun b => -E b)) i j k).2]
  simp only [frameMaxwellWedgeImag,frameWedge₁₂,frameTwoEval_axes]
  simp only [frameTwoEval_contraction,realPointContraction,realPointWedge]

set_option linter.unusedSimpArgs false in
theorem orthoStarOne_four_reads (u : RealFrameSlots) :
    signedStarOneAxis ηLorentzFour 1 u 0 1 2 = -u 3 ∧
    signedStarOneAxis ηLorentzFour 1 u 0 1 3 = u 2 ∧
    signedStarOneAxis ηLorentzFour 1 u 0 2 3 = -u 1 ∧
    signedStarOneAxis ηLorentzFour 1 u 1 2 3 = -u 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    norm_num [signedStarOneAxis,ηLorentzFour_det,ηLorentzFour_inv_diagonal,
      physicalFrameVector_diagonal,lorentzDiagonal,Fin.sum_univ_succ,
      eps_eq01,eps_eq02,eps_eq03,eps_eq12,eps_eq13,eps_eq23,eps3012,eps2013,eps1023,eps0123]

theorem orthoMaxwell_wedge_all_three_actual (E B : Fin 3 → ℝ) (T : RealFrameSlots)
    (i j k : Ix4) :
    frameMaxwellWedgeImag (orthoEM2 E B) (orthoEM2 B (fun b => -E b)) T
        (frameUnit i) (frameUnit j) (frameUnit k) =
      signedStarOneAxis ηLorentzFour 1
        (ricciCovectorFromStress (emStressPointMatrix ηLorentzFour (orthoEM2 E B)) T) i j k := by
  let F := orthoEM2 E B
  let G := orthoEM2 B (fun b => -E b)
  let u := ricciCovectorFromStress (emStressPointMatrix ηLorentzFour F) T
  let W := fun i j k : Ix4 => frameMaxwellWedgeImag F G T (frameUnit i) (frameUnit j) (frameUnit k)
  let P := signedStarOneAxis ηLorentzFour 1 u
  have h₁ (i j k : Ix4) : (W j i k - P j i k) = -(W i j k - P i j k) := by
    rw [show W j i k = -W i j k from frameMaxwellWedgeImag_swap_first F G T i j k
      (orthoForm_is_skew E B) (orthoForm_is_skew B (fun b => -E b)),
      show P j i k = -P i j k from signedStarOneAxis_swap_first _ _ _ i j k]
    ring
  have h₂ (i j k : Ix4) : (W i k j - P i k j) = -(W i j k - P i j k) := by
    rw [show W i k j = -W i j k from frameMaxwellWedgeImag_swap_second F G T i j k
      (orthoForm_is_skew E B) (orthoForm_is_skew B (fun b => -E b)),
      show P i k j = -P i j k from signedStarOneAxis_swap_second _ _ _ i j k]
    ring
  obtain ⟨e012,e013,e023,e123⟩ := orthoMaxwell_wedge_reads_ricci E B T
  obtain ⟨p012,p013,p023,p123⟩ := orthoStarOne_four_reads u
  have hRead (i j k : Ix4) : W i j k = (orthoWedgeStress E B T i j k).im :=
    orthoFrameWedgeImag_read E B T i j k
  have hRic (a : Ix4) : u a = orthoRicciOne E B T a := orthoRicciCovector_read E B T a
  have h012 : W 0 1 2 - P 0 1 2 = 0 := by
    rw [hRead,e012,show P 0 1 2 = -u 3 from p012,hRic]
    simp [Complex.mul_im]
  have h013 : W 0 1 3 - P 0 1 3 = 0 := by
    rw [hRead,e013,show P 0 1 3 = u 2 from p013,hRic]
    simp [Complex.mul_im]
  have h023 : W 0 2 3 - P 0 2 3 = 0 := by
    rw [hRead,e023,show P 0 2 3 = -u 1 from p023,hRic]
    simp [Complex.mul_im]
  have h123 : W 1 2 3 - P 1 2 3 = 0 := by
    rw [hRead,e123,show P 1 2 3 = -u 0 from p123,hRic]
    simp [Complex.mul_im]
  exact sub_eq_zero.mp (threeForm_zero_on_basis (fun i j k => W i j k - P i j k)
    h₁ h₂ h012 h013 h023 h123 i j k)

theorem orthoMaxwell_wedge_all_vectors_actual (E B : Fin 3 → ℝ) (T u v w : RealFrameSlots) :
    frameMaxwellWedgeImag (orthoEM2 E B) (orthoEM2 B (fun b => -E b)) T u v w =
      signedStarOneEval ηLorentzFour 1
        (ricciCovectorFromStress (emStressPointMatrix ηLorentzFour (orthoEM2 E B)) T) u v w := by
  rw [frameMaxwellWedgeImag_expand,actualSignedStarOne_expand]
  simp only [orthoMaxwell_wedge_all_three_actual]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.orthoPointStress_reads_sameStress
#print axioms EMClassification.Tod4.orthoMaxwell_wedge_all_three_actual
#print axioms EMClassification.Tod4.orthoMaxwell_wedge_all_vectors_actual
