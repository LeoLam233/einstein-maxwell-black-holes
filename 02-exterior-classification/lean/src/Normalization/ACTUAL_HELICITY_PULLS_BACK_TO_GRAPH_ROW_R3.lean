import TOD2_NORM_ACTUAL_HELICITY_READS_STATIONARY_FRAME
import TOD2_NORM_ACTUAL_SAME_PLANAR_TWIST_FROM_RAW_R4
import TOD2_NORM_ACTUAL_TILTED_CARTESIAN_FRAME_COHERENCE_R4
import TOD2_NORM_SAME_NATIVE_MAXWELL_DEFECT_WEIGHTED_R3

/-! Relate both sides of the physical helicity equation to
the derivative of exactly one native scalar. The same
true tilted tangent and the same true orthonormal pair
are used, including the genuinely vertical derivative. -/
namespace EMClassification
open Matrix Tod4 RadialLiftIVP
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
set_option maxRecDepth 4780
set_option maxHeartbeats 4500000
local notation "E" => SpaceModel
local notation "U" => NormTransverseCylinder

def normActualPhysicalMaxwellComplexCovector (F W:FourMatrix) : E→L[ℝ]ℂ :=
  ∑i:Ix3,(PiLp.proj 2 (fun _ : Ix3=>ℝ) i).smulRight (complexPhysicalPair F W 0 i.succ)

theorem norm_actual_physical_complex_covector_axis_slots (F W:FourMatrix) (u:Ix3→ℝ) :
    normActualPhysicalMaxwellComplexCovector F W (WithLp.toLp 2 u)=
      ∑i:Ix3,(u i:ℂ)*complexPhysicalPair F W 0 i.succ := by
  unfold normActualPhysicalMaxwellComplexCovector
  simp only [_root_.sum_apply,ContinuousLinearMap.smulRight_apply,Complex.real_smul]
  rfl

theorem norm_actual_same_complex_covector_stationary_frame_rows
    (F W:FourMatrix) (Y e₀ e₁:Ix3→ℝ) :
    let J := normOriginalStationaryFrameColumns Y e₀ e₁
    let K := complexPhysicalPair (Jᵀ*F*J) (Jᵀ*W*J)
    let d := normActualPhysicalMaxwellComplexCovector F W
    d (WithLp.toLp 2 e₀)=K 0 2 ∧ d (WithLp.toLp 2 e₁)=K 0 3 := by
  intro J K d
  change normActualPhysicalMaxwellComplexCovector F W _=_ ∧
    normActualPhysicalMaxwellComplexCovector F W _=_
  rw [norm_actual_physical_complex_covector_axis_slots,norm_actual_physical_complex_covector_axis_slots]
  have S₁ := norm_actual_stationary_covector_row_read F Y e₀ e₁
  have S₂ := norm_actual_stationary_covector_row_read W Y e₀ e₁
  unfold K complexPhysicalPair
  rw [S₁.2.1,S₂.2.1,S₁.2.2,S₂.2.2]
  constructor <;> simp [dotProduct,Fin.sum_univ_succ] <;> ring

theorem norm_actual_same_native_helicity_in_true_tilted_tangent_slots
    (G F:FourMatrix) (b:E→Ix3→ℝ) (Y:Ix3→ℝ) (M:TransverseMatrix)
    (Z:ℝ) (v:NormPlane→ℝ) (x:U) (vr:DifferentiableAt ℝ v x.2)
    (N f β:ℝ) (N0:0<N) (β0:0<β) (eq:N^2=f+β^2)
    (gd:G.det<0) (alt:∀i j,F i j= -F j i)
    (ori:0<(normOriginalStationaryFrameColumns Y
      (normTransverseActualOrthoBasis (b (normPhysicalUnscaledTransverseCollar Z v x)) M 0)
      (normTransverseActualOrthoBasis (b (normPhysicalUnscaledTransverseCollar Z v x)) M 1)).det)
    (met:let e := normTransverseActualOrthoBasis (b (normPhysicalUnscaledTransverseCollar Z v x)) M
       let J := normOriginalStationaryFrameColumns Y (e 0) (e 1)
       normTwistGram f β=Jᵀ*G*J) :
    let P := normPhysicalUnscaledTransverseCollar Z v
    let e := normTransverseActualOrthoBasis (b (P x)) M
    let J := normOriginalStationaryFrameColumns Y (e 0) (e 1)
    let W := physicalPointDual G F 1
    let A := J*normStationaryTimeToUnitNormal N β
    let U₀ := complexPhysicalPair (Aᵀ*F*A) (Aᵀ*W*A)
    let d := normActualPhysicalMaxwellComplexCovector F W
    let w := d (fderiv ℝ P x normPhysicalTransverseVerticalAxis)
    let q := fun i=>normActualTransverseShiftOffPlane (normActualTransverseShiftRatio b) Z v x i
    let h := fun i=>d (fderiv ℝ P x (normPhysicalTransverseHorizontalAxis i))
    let u := fun i:Fin 2=>∑j:Fin 2,(M i j:ℂ)*(h j-(q j:ℂ)*w)
    u 0+Complex.I*u 1=((f/(N+β):ℝ):ℂ)*(U₀ 0 2+Complex.I*U₀ 0 3) := by
  intro P e J W A U₀ d w q h u
  have O : 0<(1:ℝ)*J.det := by rw [one_mul];exact ori
  have row := norm_actual_same_stationary_frame_Maxwell_helicity_rows G F J N f β N0 β0 eq 1
    (Or.inl rfl) gd O met alt
  obtain ⟨d₀,d₁⟩ := norm_actual_same_complex_covector_stationary_frame_rows F W Y (e 0) (e 1)
  have axis (i:Fin 2) : WithLp.toLp 2 (e i)=
      ∑j:Fin 2,M i j • normOriginalCartesianHorizontalRead (b (P x)) j := by
    ext a
    simp [e,normTransverseActualOrthoBasis,normOriginalCartesianHorizontalRead]
  have read (i:Fin 2) : d (WithLp.toLp 2 (e i))=u i :=
    (congrArg d (axis i)).trans (norm_actual_same_section_horizontal_fields_receive_one_scalar b Z v x vr d M i)
  have e₀ : complexPhysicalPair (Jᵀ*F*J) (Jᵀ*W*J) 0 2=u 0 := d₀.symm.trans (read 0)
  have e₁ : complexPhysicalPair (Jᵀ*F*J) (Jᵀ*W*J) 0 3=u 1 := d₁.symm.trans (read 1)
  change complexPhysicalPair (Jᵀ*F*J) (Jᵀ*W*J) 0 2+
    Complex.I*(complexPhysicalPair (Jᵀ*F*J) (Jᵀ*W*J) 0 3)=
      ((f/(N+β):ℝ):ℂ)*(U₀ 0 2+Complex.I*U₀ 0 3) at row
  rwa [e₀,e₁] at row

end
end EMClassification
#print axioms EMClassification.norm_actual_physical_complex_covector_axis_slots
#print axioms EMClassification.norm_actual_same_complex_covector_stationary_frame_rows
#print axioms EMClassification.norm_actual_same_native_helicity_in_true_tilted_tangent_slots
