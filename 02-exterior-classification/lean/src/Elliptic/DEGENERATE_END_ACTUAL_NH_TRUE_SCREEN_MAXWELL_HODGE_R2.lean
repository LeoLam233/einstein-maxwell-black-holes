import TOD4_DEGENERATE_END_ACTUAL_NH_TRUE_SCREEN_MAXWELL_CONSERVATION_R2

/-! The signed two-dimensional Hodge equation obtained from
the physical Maxwell conservation on the identical screen.
In an oriented orthonormal screen this star is (-w₁,w₀). -/
namespace EMClassification.Tod4
open Function Set Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive
open scoped BigOperators
noncomputable section

def actualNHScreenPhysicalHodge
    (a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (w : Fin 2→ℝ) : Fin 2→ℝ :=
  (actualNHScreenDensity a b c x)⁻¹ •
    (actualNHScreenCov a b c x).mulVec (actualNHScreenAlternation.transpose.mulVec w)

theorem actualNH_screen_physical_inverse_multiplies_same_metric
    (a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (d : gncScreenDet (a x) (b x) (c x)≠0) :
    actualNHScreenCov a b c x*actualNHScreenInverse a b c x=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualNHScreenCov,actualNHScreenInverse,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp [d] <;> unfold gncScreenDet <;> ring

theorem actualNH_same_physical_screen_magnetic_current
    (h₁ h₂ a b c ζ : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (d : gncScreenDet (a x) (b x) (c x)≠0) (i : Fin 2) :
    (∑ j : Fin 2,∑ k : Fin 2,actualNHScreenRaisedH h₁ h₂ a b c x j*
      actualNHScreenInverse a b c x i k*actualNHScreenMagnetic ζ x j k)=
    (ζ x/gncScreenDet (a x) (b x) (c x))*
      actualNHScreenAlternation.transpose.mulVec (fun j=>actualNHScreenOneForm h₁ h₂ j x) i := by
  fin_cases i <;>
    simp [actualNHScreenRaisedH,actualNHScreenInverse,actualNHScreenMagnetic,actualNHScreenAlternation,
      actualNHScreenOneForm,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;>
    field_simp [d] <;> unfold gncScreenDet <;> ring

theorem actualNH_true_signed_screen_Maxwell_hodge_from_raised_conservation
    (h₁ h₂ a b c ψ ζ : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (d : 0<gncScreenDet (a x) (b x) (c x))
    (bD : DifferentiableAt ℝ (actualNHScreenPhysicalMagnetism a b c ζ) x)
    (eq : ∀ i : Fin 2,
      actualNHScreenDensity a b c x*actualNHScreenRadialMaxwellCoefficient h₁ h₂ a b c ψ ζ x i+
        ∑ j : Fin 2,chartPartial (fun y=>actualNHScreenAlternation j i*
          actualNHScreenPhysicalMagnetism a b c ζ y) x (actualNHScreenIx j)=0) :
    let h := fun j=>actualNHScreenOneForm h₁ h₂ j x
    let dψ := fun j=>chartPartial ψ x (actualNHScreenIx j)
    let dβ := fun j=>chartPartial (actualNHScreenPhysicalMagnetism a b c ζ) x (actualNHScreenIx j)
    let β := actualNHScreenPhysicalMagnetism a b c ζ x
    actualNHScreenPhysicalHodge a b c x (dβ-β • h)=dψ-ψ x • h := by
  intro h dψ dβ β
  let ρ := actualNHScreenDensity a b c x
  let γ := actualNHScreenCov a b c x
  let Q := actualNHScreenInverse a b c x
  let E := actualNHScreenAlternation.transpose
  have I : γ*Q=1 := actualNH_screen_physical_inverse_multiplies_same_metric a b c x d.ne'
  have ρ₀ : ρ≠0 := (Real.sqrt_pos.mpr d).ne'
  have ρsq : ρ^2=gncScreenDet (a x) (b x) (c x) := Real.sq_sqrt d.le
  have rβ : ρ*(ζ x/gncScreenDet (a x) (b x) (c x))=β := by
    change ρ*(ζ x/gncScreenDet (a x) (b x) (c x))=ζ x/ρ
    rw [←ρsq]
    field_simp [ρ₀]
  have L (i : Fin 2) : actualNHScreenRaisedH h₁ h₂ a b c x i=Q.mulVec h i := by
    unfold actualNHScreenRaisedH Q Matrix.mulVec dotProduct
    simp only [Fin.sum_univ_two]
    rfl
  have Dβ (i j : Fin 2) :
      chartPartial (fun y=>actualNHScreenAlternation j i*actualNHScreenPhysicalMagnetism a b c ζ y)
        x (actualNHScreenIx j)=E i j*dβ j := by
    unfold chartPartial
    have A := (bD.hasFDerivAt.const_mul (actualNHScreenAlternation j i)).fderiv
    change fderiv ℝ (fun y=>actualNHScreenAlternation j i*actualNHScreenPhysicalMagnetism a b c ζ y) x=_ at A
    rw [A,_root_.smul_apply,smul_eq_mul]
    rfl
  have W : E.mulVec (dβ-β • h)=ρ • Q.mulVec (dψ-ψ x • h) := by
    funext i
    have e := eq i
    unfold actualNHScreenRadialMaxwellCoefficient at e
    rw [L,actualNH_same_physical_screen_magnetic_current h₁ h₂ a b c ζ x d.ne' i] at e
    simp_rw [Dβ] at e
    change ρ*(ψ x*(Q.mulVec h i)-Q.mulVec dψ i-
      (ζ x/gncScreenDet (a x) (b x) (c x))*E.mulVec h i)+E.mulVec dβ i=0 at e
    have e' : ρ*(ψ x*(Q.mulVec h i)-Q.mulVec dψ i)-β*E.mulVec h i+E.mulVec dβ i=0 := by
      rw [←rβ]
      linarith only [e]
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_sub,Matrix.mulVec_smul]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [e']
  change ρ⁻¹ • γ.mulVec (E.mulVec (dβ-β • h))=_
  rw [W,Matrix.mulVec_smul,Matrix.mulVec_mulVec,I,Matrix.one_mulVec,smul_smul,inv_mul_cancel₀ ρ₀,one_smul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_screen_physical_inverse_multiplies_same_metric
#print axioms EMClassification.Tod4.actualNH_same_physical_screen_magnetic_current
#print axioms EMClassification.Tod4.actualNH_true_signed_screen_Maxwell_hodge_from_raised_conservation
