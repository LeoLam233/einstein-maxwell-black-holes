import TOD4_HORIZONTAL_CONTACT_FROM_SAME_PHYSICAL_IDENTITIES_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.PairedGeometry
open scoped Topology BigOperators Matrix
noncomputable section

def c30rTod5ActualContactD (f : SpaceModel→ℝ) (x : SpaceModel) : V3 :=
  fun i=>fderiv ℝ f x (endUnitAxis i)

private theorem c30rTod5_true_intrinsic_divergence_reads_the_same_germ
    (h : SpatialCov2) (V W : SpaceModel→V3) (x : SpaceModel)
    (H : V=ᶠ[𝓝 x]W) :
    actualHorizontalIntrinsicDivergence h V x=actualHorizontalIntrinsicDivergence h W x := by
  have E (i : Ix3) : (fun y=>V y i)=ᶠ[𝓝 x](fun y=>W y i) :=
    H.mono (fun _ a=>congrFun a i)
  unfold actualHorizontalIntrinsicDivergence normCutSpatialPartial
  simp only [(E _).fderiv_eq,H.self_of_nhds]

private theorem c30rTod5_true_intrinsic_divergence_add_at
    (h : SpatialCov2) (V W : SpaceModel→V3) (x : SpaceModel)
    (v : ∀ i,DifferentiableAt ℝ (fun z=>V z i) x)
    (w : ∀ i,DifferentiableAt ℝ (fun z=>W z i) x) :
    actualHorizontalIntrinsicDivergence h (fun z i=>V z i+W z i) x=
      actualHorizontalIntrinsicDivergence h V x+actualHorizontalIntrinsicDivergence h W x := by
  unfold actualHorizontalIntrinsicDivergence normCutSpatialPartial
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have fA : fderiv ℝ (fun z=>V z i+W z i) x=
      fderiv ℝ (fun z=>V z i) x+fderiv ℝ (fun z=>W z i) x :=
    ((v i).hasFDerivAt.add (w i).hasFDerivAt).fderiv
  dsimp only
  rw [fA]
  simp only [ContinuousLinearMap.add_apply,mul_add,Finset.sum_add_distrib]
  ring

private theorem c30rTod5_true_intrinsic_divergence_smul_at
    (h : SpatialCov2) (V : SpaceModel→V3) (f : SpaceModel→ℝ) (x : SpaceModel)
    (v : ∀ i,DifferentiableAt ℝ (fun z=>V z i) x) (d : DifferentiableAt ℝ f x) :
    actualHorizontalIntrinsicDivergence h (fun z i=>f z*V z i) x=
      f x*actualHorizontalIntrinsicDivergence h V x+c30rTod5ActualContactD f x ⬝ᵥ (V x) := by
  unfold actualHorizontalIntrinsicDivergence normCutSpatialPartial dotProduct
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have fA : (fderiv ℝ (fun z=>f z*V z i) x) (endUnitAxis i)=
      (f x • fderiv ℝ (fun z=>V z i) x+V x i • fderiv ℝ f x) (endUnitAxis i) :=
    congrArg (fun D : SpaceModel→L[ℝ]ℝ=>D (endUnitAxis i))
      (d.hasFDerivAt.mul (v i).hasFDerivAt).fderiv
  dsimp only
  rw [fA]
  have sum : (∑ k : Ix3,normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis k) i*(f x*V x k))=
      ∑ k : Ix3,f x*(normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis k) i*V x k) := by
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  rw [sum,←Finset.mul_sum]
  simp only [c30rTod5ActualContactD,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

private theorem c30rTod5_one_native_frame_keeps_the_true_scalar_vector_contraction
    (A : Matrix Ix3 Ix3 ℝ) (D : IsUnit A.det) (u v : V3) :
    u ⬝ᵥ v=dot3 (A.transpose *ᵥ u) (A⁻¹ *ᵥ v) := by
  have h (x y : V3) : dot3 x y=x ⬝ᵥ y := by simp [dot3,dotProduct,Fin.sum_univ_succ,add_assoc]
  calc
    u ⬝ᵥ v = u ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ v)) := by
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ D,Matrix.one_mulVec]
    _ = _ := by rw [h,dotProduct_mulVec,Matrix.mulVec_transpose]

set_option maxHeartbeats 0 in
/-- Actual spatial Maxwell divergences and the real Raychaudhuri
acceleration current, measured in one original horizontal h, give
the full divergence of the SAME squared-gap current. Product
differentiation and the transformation of each true scalar
differential are proved in the original coordinates, so no
separate product-divergence or independent Euclidean current
is supplied as a contact hypothesis. -/
theorem c30rTod5_the_same_native_Maxwell_and_acceleration_fields_give_the_full_intrinsic_contact_current
    (h : SpatialCov2) (x : SpaceModel) (A : Matrix Ix3 Ix3 ℝ) (det : IsUnit A.det)
    (m p j N : SpaceModel→ℝ) (E E₁ B₁ F Z : SpaceModel→V3)
    (X B c : V3) (K₂ : ℝ)
    (dM : DifferentiableAt ℝ m x) (dP : DifferentiableAt ℝ p x) (dJ : DifferentiableAt ℝ j x)
    (dE : ∀ i,DifferentiableAt ℝ (fun y=>E y i) x)
    (dE₁ : ∀ i,DifferentiableAt ℝ (fun y=>E₁ y i) x)
    (dB₁ : ∀ i,DifferentiableAt ℝ (fun y=>B₁ y i) x)
    (dF : ∀ i,DifferentiableAt ℝ (fun y=>F y i) x)
    (N₀ : N x≠0) :
    let U : SpaceModel→V3 := fun y i=>E y i+p y*E₁ y i+j y*B₁ y i
    let e := A⁻¹ *ᵥ E x
    let e₁ := A⁻¹ *ᵥ E₁ x
    let b₁ := A⁻¹ *ᵥ B₁ x
    let P := pRaw (p x) (j x) e₁ b₁
    let Q := qRaw (p x) (j x) e₁ b₁
    let S := sq3 e₁+sq3 b₁
    let q := fun y=>m y^2-N y^2
    (B+Q=m x • c)→
    (A.transpose *ᵥ c30rTod5ActualContactD m x=N x • (e+P)-m x • cross3 X c)→
    (A.transpose *ᵥ c30rTod5ActualContactD p x=horizontalElectricDerivative (N x) X e₁ b₁)→
    (A.transpose *ᵥ c30rTod5ActualContactD j x=horizontalMagneticDerivative (N x) X e₁ b₁)→
    (actualHorizontalIntrinsicDivergence h E x=
      dot3 c (horizontalMagneticDerivative (N x) X e B))→
    (actualHorizontalIntrinsicDivergence h E₁ x=
      dot3 c (horizontalMagneticDerivative (N x) X e₁ b₁))→
    (actualHorizontalIntrinsicDivergence h B₁ x=
      -dot3 c (horizontalElectricDerivative (N x) X e₁ b₁))→
    (actualHorizontalIntrinsicDivergence h F x=
      N x*(K₂-(N x)^2/2*sq3 c+sq3 e+sq3 B+S))→
    (actualHorizontalContactIntrinsicCurrent h N q Z=ᶠ[𝓝 x](fun y i=>m y*U y i-F y i))→
    actualHorizontalIntrinsicDivergence h (actualHorizontalContactIntrinsicCurrent h N q Z) x=
      -N x*contactJActual (N x) (m x) S K₂ (dot3 X (cross3 e₁ b₁)) c e B P := by
  intro U e e₁ b₁ P Q S q mc dm dp dj maxE maxE₁ maxB₁ acc evt
  let Up : SpaceModel→V3 := fun y i=>p y*E₁ y i
  let Uj : SpaceModel→V3 := fun y i=>j y*B₁ y i
  let E' : SpaceModel→V3 := fun y i=>E y i+Up y i
  have dUp (i : Ix3) : DifferentiableAt ℝ (fun y=>Up y i) x := dP.mul (dE₁ i)
  have dUj (i : Ix3) : DifferentiableAt ℝ (fun y=>Uj y i) x := dJ.mul (dB₁ i)
  have dE' (i : Ix3) : DifferentiableAt ℝ (fun y=>E' y i) x := (dE i).add (dUp i)
  have dU (i : Ix3) : DifferentiableAt ℝ (fun y=>U y i) x := (dE' i).add (dUj i)
  have vec : A⁻¹ *ᵥ U x=e+P := by
    change A⁻¹ *ᵥ ((E x+p x • E₁ x)+j x • B₁ x)=_
    rw [Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]
    funext i
    simp only [P,pRaw,Pi.add_apply,Pi.smul_apply,smul_eq_mul,e,e₁,b₁]
    ring
  have dsum : actualHorizontalIntrinsicDivergence h U x=
      -(N x)*(m x)*sq3 c+dot3 (e+P) (cross3 X c)-(N x)*S-
        2*dot3 X (cross3 e₁ b₁) := by
    have eq : U=(fun y i=>E' y i+Uj y i) := rfl
    rw [eq,c30rTod5_true_intrinsic_divergence_add_at h E' Uj x dE' dUj,
      c30rTod5_true_intrinsic_divergence_add_at h E Up x dE dUp,
      c30rTod5_true_intrinsic_divergence_smul_at h E₁ p x dE₁ dP,
      c30rTod5_true_intrinsic_divergence_smul_at h B₁ j x dB₁ dJ,
      c30rTod5_one_native_frame_keeps_the_true_scalar_vector_contraction A det _ (E₁ x),
      c30rTod5_one_native_frame_keeps_the_true_scalar_vector_contraction A det _ (B₁ x),
      dp,dj]
    exact (by
      have r := horizontalMaxwell_divergence_combine (N x) (m x) (p x) (j x) X c e B e₁ b₁
        (actualHorizontalIntrinsicDivergence h E x) (actualHorizontalIntrinsicDivergence h E₁ x)
        (actualHorizontalIntrinsicDivergence h B₁ x) mc maxE maxE₁ maxB₁
      change _= -(N x)*(m x)*sq3 c+dot3 (e+P) (cross3 X c)-N x*S-
        2*dot3 X (cross3 e₁ b₁) at r
      linarith only [r])
  let M : SpaceModel→V3 := fun y i=>m y*U y i
  have dM' (i : Ix3) : DifferentiableAt ℝ (fun y=>M y i) x := dM.mul (dU i)
  have dF' (i : Ix3) : DifferentiableAt ℝ (fun y=> (-1:ℝ)*F y i) x := (dF i).const_mul (-1)
  have dcurrent : actualHorizontalIntrinsicDivergence h (actualHorizontalContactIntrinsicCurrent h N q Z) x=
      dot3 (A.transpose *ᵥ c30rTod5ActualContactD m x) (e+P)+
        m x*actualHorizontalIntrinsicDivergence h U x-actualHorizontalIntrinsicDivergence h F x := by
    rw [c30rTod5_true_intrinsic_divergence_reads_the_same_germ h _ _ x evt]
    have eq : (fun y i=>m y*U y i-F y i)=(fun y i=>M y i+(-1:ℝ)*F y i) := by
      funext y i; dsimp only [M]; ring
    rw [eq,c30rTod5_true_intrinsic_divergence_add_at h M (fun y i=>(-1:ℝ)*F y i) x dM' dF',
      c30rTod5_true_intrinsic_divergence_smul_at h U m x dU dM,
      c30rTod5_true_intrinsic_divergence_smul_at h F (fun _=>(-1:ℝ)) x dF (differentiableAt_const _),
      c30rTod5_one_native_frame_keeps_the_true_scalar_vector_contraction A det _ (U x),vec]
    have zero : c30rTod5ActualContactD (fun _=>(-1:ℝ)) x=0 := by
      funext i; simp [c30rTod5ActualContactD]
    rw [zero,zero_dotProduct]
    ring
  exact horizontalContact_divergence_receipt (N x) (m x) S K₂ (dot3 X (cross3 e₁ b₁)) e B P c (cross3 X c)
    (A.transpose *ᵥ c30rTod5ActualContactD m x) N₀
    (actualHorizontalIntrinsicDivergence h U x) (actualHorizontalIntrinsicDivergence h F x)
    (actualHorizontalIntrinsicDivergence h (actualHorizontalContactIntrinsicCurrent h N q Z) x)
    dm dsum acc dcurrent

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_native_Maxwell_and_acceleration_fields_give_the_full_intrinsic_contact_current
