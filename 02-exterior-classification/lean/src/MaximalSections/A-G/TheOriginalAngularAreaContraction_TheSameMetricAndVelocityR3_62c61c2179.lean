import C30RTod5TheTruePositiveAngularChartChangesTransportTheSamePhysicalAreaContractionWithoutASecondFormR2

namespace EMClassification.Tod4
open Set Matrix
open EMClassification.Tod3.Recovery
noncomputable section
set_option autoImplicit false
local notation "A₂" => EuclideanSpace ℝ (Fin 2)

private theorem angularBasisRow (J:A₂→L[ℝ]A₂) (w:A₂) (i:Fin 2) :
    (J w) i=w 0*(J (knActualAngularAxis 0)) i+w 1*(J (knActualAngularAxis 1)) i := by
  have E : w=w 0•knActualAngularAxis 0+w 1•knActualAngularAxis 1 := by
    ext k
    fin_cases k <;> simp [knActualAngularAxis,EuclideanSpace.single_apply]
  conv_lhs => rw [E]
  simp only [map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]

private theorem angularWedgeRow (J:A₂→L[ℝ]A₂) (v w:A₂) :
    (J v) 0*(J w) 1-(J v) 1*(J w) 0=
      (c30rTod5NativeAngularJacobian J).det*(v 0*w 1-v 1*w 0) := by
  rw [angularBasisRow J v 0,angularBasisRow J v 1,angularBasisRow J w 0,angularBasisRow J w 1,
    Matrix.det_fin_two]
  dsimp only [c30rTod5NativeAngularJacobian]
  ring

private theorem angularCovectorRow {U:Set A₂} (R:KNActualHorizonAngularKillingRoom U)
    (z w:A₂) :
    knActualHorizonRoomAreaCovector R z w=knActualHorizonRoomArea R z*
      ((c30rTod5NativeAreaVelocity R z) 0*w 1-(c30rTod5NativeAreaVelocity R z) 1*w 0) := by
  have h₀ : (c30rTod5NativeAreaVelocity R z) 0=R.u z := by
    simp [c30rTod5NativeAreaVelocity,knActualAngularAxis,EuclideanSpace.single_apply]
  have h₁ : (c30rTod5NativeAreaVelocity R z) 1=R.v z := by
    simp [c30rTod5NativeAreaVelocity,knActualAngularAxis,EuclideanSpace.single_apply]
  rw [h₀,h₁]
  change -(knActualHorizonRoomArea R z*R.v z)*w 0+(knActualHorizonRoomArea R z*R.u z)*w 1=_
  ring

/-- Recover the actual signed contraction without changing the original
chart tables. The sign labels are those induced by one real oriented
radial collar; they correct orientation reversal but leave the measured
Gram, the Killing velocity and the unsigned area unchanged. -/
theorem c30rTod5_the_actual_handedness_of_two_original_angular_charts_transports_their_literal_area_contraction_on_the_same_physical_overlap
    {U V : Set A₂} (A : KNActualHorizonAngularKillingRoom U)
    (B : KNActualHorizonAngularKillingRoom V) (x y:A₂)
    (J:A₂→L[ℝ]A₂) (ε₁ ε₂:ℝ)
    (s₁ : ε₁=1∨ε₁= -1) (s₂ : ε₂=1∨ε₂= -1)
    (sign : 0<ε₁*(c30rTod5NativeAngularJacobian J).det*ε₂)
    (g : c30rTod5NativeAngularGram A x =
      (c30rTod5NativeAngularJacobian J).transpose*c30rTod5NativeAngularGram B y*
        c30rTod5NativeAngularJacobian J)
    (v : J (c30rTod5NativeAreaVelocity A x)=c30rTod5NativeAreaVelocity B y) :
    knActualHorizonRoomArea A x=|(c30rTod5NativeAngularJacobian J).det| * knActualHorizonRoomArea B y ∧
    ε₁•knActualHorizonRoomAreaCovector A x=(ε₂•knActualHorizonRoomAreaCovector B y).comp J := by
  let P := c30rTod5NativeAngularJacobian J
  have detRead {W:Set A₂} (L:KNActualHorizonAngularKillingRoom W) (z:A₂) :
      (c30rTod5NativeAngularGram L z).det=L.E z*L.G z-(L.F z)^2 := by
    rw [Matrix.det_fin_two]
    change L.E z*L.G z-L.F z*L.F z=L.E z*L.G z-(L.F z)^2
    rw [pow_two]
  have measureRead {W:Set A₂} (L:KNActualHorizonAngularKillingRoom W) (z:A₂) :
      knActualHorizonRoomArea L z=Real.sqrt ((c30rTod5NativeAngularGram L z).det) := by
    rw [detRead]
    unfold knActualHorizonRoomArea
    rw [pow_two]
  have detG : (c30rTod5NativeAngularGram A x).det=P.det^2*(c30rTod5NativeAngularGram B y).det := by
    rw [g,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    change P.det*(c30rTod5NativeAngularGram B y).det*P.det=_
    ring
  have hρ : knActualHorizonRoomArea A x=|P.det| * knActualHorizonRoomArea B y := by
    rw [measureRead A,measureRead B,detG,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  have sc : ε₁*|P.det|=ε₂*P.det := by
    change 0<ε₁*P.det*ε₂ at sign
    rcases s₁ with s₁|s₁ <;> rcases s₂ with s₂|s₂ <;> rw [s₁,s₂] at sign ⊢
    · have h : 0<P.det := by simpa using sign
      rw [abs_of_pos h] <;> ring
    · have h : P.det<0 := by simpa using sign
      rw [abs_of_neg h] <;> ring
    · have h : P.det<0 := by simpa using sign
      rw [abs_of_neg h] <;> ring
    · have h : 0<P.det := by simpa using sign
      rw [abs_of_pos h] <;> ring
  refine ⟨hρ,?_⟩
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [angularCovectorRow A,angularCovectorRow B,←v,angularWedgeRow J,hρ]
  change ε₁*(|P.det| * knActualHorizonRoomArea B y*_) =
    ε₂*(knActualHorizonRoomArea B y*(P.det*_))
  rw [show ε₁*(|P.det| * knActualHorizonRoomArea B y*_) =
      (ε₁*|P.det|)*(knActualHorizonRoomArea B y*
        ((c30rTod5NativeAreaVelocity A x) 0*w 1-(c30rTod5NativeAreaVelocity A x) 1*w 0)) by ring,
    sc]
  ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_handedness_of_two_original_angular_charts_transports_their_literal_area_contraction_on_the_same_physical_overlap