import TOD4_ACTUAL_WEDGE_RICCI_R8
import TOD4_ACTUAL_LORENTZ_HODGE_SQUARE_R5

/-! The very same Maxwell stress is unchanged by the actual
oriented Lorentz Hodge dual in every physical written chart.
In particular a Ricci-null equality may also be read with *F. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology BigOperators Matrix
noncomputable section

theorem physicalFlatDual_stress_invariant (F : FourMatrix)
    (hF : ∀ i j,F i j = -F j i) :
    emStressPointMatrix ηLorentzFour (physicalPointDual ηLorentzFour F 1) =
      emStressPointMatrix ηLorentzFour F := by
  rw [orthoEM2_general_skew F hF,actualHodge_flat_electric_magnetic,one_smul]
  ext i j
  rw [orthoPointStress_reads_sameStress,orthoPointStress_reads_sameStress]
  fin_cases i <;> fin_cases j <;>
    simp [orthoEMStress,orthoEM2,lorentzDiagonal,Fin.sum_univ_succ] <;> ring

theorem physicalFlatStress_time_energy (E B : Fin 3 → ℝ) :
    2*emStressPointMatrix ηLorentzFour (orthoEM2 E B) 0 0 =
      (∑ i : Fin 3,E i^2) + ∑ i : Fin 3,B i^2 := by
  rw [orthoPointStress_reads_sameStress]
  norm_num [orthoEMStress,orthoEM2,lorentzDiagonal,Fin.sum_univ_succ]
  ring

theorem physicalPointDual_same_stress
    (g F J : FourMatrix) (s : ℝ) (hs : s=1 ∨ s= -1)
    (hJ : IsUnit J.det) (hMet : g=J.transpose*ηLorentzFour*J)
    (hSkew : ∀ i j,F i j = -F j i) :
    emStressPointMatrix g (physicalPointDual g F s) = emStressPointMatrix g F := by
  obtain ⟨K,hK,hG,hS⟩ := trueLorentz_frame_oriented g J s hs hJ hMet
  let Q := K⁻¹
  let F₀ := Q.transpose*F*Q
  have hQK : Q*K=1 := Matrix.nonsing_inv_mul K hK
  have hQKt : K.transpose*Q.transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose hQK
  have hForm : F=K.transpose*F₀*K := by
    calc
      _ = (K.transpose*Q.transpose)*F*(Q*K) := by rw [hQKt,hQK,one_mul,mul_one]
      _ = _ := by unfold F₀; noncomm_ring
  have hFt : F.transpose = -F := by ext i j; exact hSkew j i
  have hF₀t : F₀.transpose= -F₀ := by
    unfold F₀
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hFt]
    noncomm_ring
  have hF₀ (i j : Ix4) : F₀ i j = -F₀ j i := congrArg (fun H : FourMatrix => H j i) hF₀t
  have hη : ηLorentzFour.det<0 := by rw [ηLorentzFour_det];norm_num
  have hNeg : g.det < 0 := by
    rw [hG]
    exact lorentzMetric_det_negative _ _ hη hK.ne_zero
  have hDual := physicalPointDual_covariant ηLorentzFour g F₀ F K s 1 hs (Or.inl rfl)
    hη hNeg hG hForm (by simpa only [mul_one] using hS)
  have a := emStressPointMatrix_covariant ηLorentzFour g
    (physicalPointDual ηLorentzFour F₀ 1) (physicalPointDual g F s) K
    (isUnit_iff_ne_zero.mpr hη.ne) (isUnit_iff_ne_zero.mpr hNeg.ne) hK hG hDual
  have b := emStressPointMatrix_covariant ηLorentzFour g F₀ F K
    (isUnit_iff_ne_zero.mpr hη.ne) (isUnit_iff_ne_zero.mpr hNeg.ne) hK hG hForm
  rw [a,b,physicalFlatDual_stress_invariant F₀ hF₀]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

theorem actualOrientedMaxwellDual_stress
    {D : Set M} (o : ActualOrientationOn D) (g F : MetricField M)
    (hLor : LorentzSignature g) (hAlt : IsAlternating F)
    (p : M) (z : SpaceTimeModel) (hz : z ∈ (extChartAt STModel p).target)
    (hD : (extChartAt STModel p).symm z ∈ D) (i j : Ix4) :
    emStress (coordTensor g p) (coordTensor (actualOrientedDual o g F) p) z i j =
      emStress (coordTensor g p) (coordTensor F p) z i j := by
  let G := coordTensor g p
  let B := coordTensor F p
  let B' := coordTensor (actualOrientedDual o g F) p
  let s := o.sign p z
  have hB : B' z=physicalPointDual (G z) (B z) s := by
    ext a b
    rw [physicalPointDual_eq_coord]
    exact actualOrientedDual_chart_receipt o g F hLor p z hz hD a b
  obtain ⟨J,hJ,hG⟩ := actualWrittenLorentz_frame g hLor p hz
  rw [←emStressPointMatrix_is_actual,←emStressPointMatrix_is_actual]
  change emStressPointMatrix (G z) (B' z) i j = emStressPointMatrix (G z) (B z) i j
  rw [hB]
  exact congrArg (fun A : FourMatrix => A i j)
    (physicalPointDual_same_stress (G z) (B z) J s (o.sign_unit p z hz hD) hJ hG
      (fun a b => coordTensor_skew F hAlt p z a b))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.physicalFlatDual_stress_invariant
#print axioms EMClassification.Tod4.physicalFlatStress_time_energy
#print axioms EMClassification.Tod4.physicalPointDual_same_stress
#print axioms EMClassification.Tod4.actualOrientedMaxwellDual_stress