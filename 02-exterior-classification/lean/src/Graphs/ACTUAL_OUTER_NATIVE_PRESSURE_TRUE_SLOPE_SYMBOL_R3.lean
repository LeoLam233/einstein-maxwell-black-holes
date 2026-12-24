import TOD4_GRAPH_ACTUAL_OUTER_SAME_PHYSICAL_PRESSURE_ANNULAR_DILATION_R2
import TOD4_MAXIMAL_GRAPH_SYMBOL_R8

open Set Filter Function Matrix
open scoped Topology Matrix ContDiff BigOperators
namespace EMClassification.Tod4
noncomputable section

private theorem nativeOuterSymmetricMatrixPair_swaps
    (A : Matrix Ix3 Ix3 ℝ) (S : ∀ i j,A i j=A j i) (u v : Ix3→ℝ) :
    u ⬝ᵥ (A *ᵥ v)=v ⬝ᵥ (A *ᵥ u) := by
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [S i j]
  ring

/-- The native annular flux is varied in its true horizontal
slope direction. The exact principal quadratic symbol has the
same inverse orbit matrix plus a nonnegative rank-one term. -/
theorem actualOuter_native_pressure_same_slope_symbol
    (γ : Matrix Ix3 Ix3 ℝ) (Λ σ : ℝ) (θ p e : Ix3→ℝ)
    (L : 0<Λ) (S : 0<σ)
    (sym : ∀ i j,γ⁻¹ i j=γ⁻¹ j i)
    (positive : 0<1-actualOuterNativePressureNormSquare γ Λ σ θ p) :
    let A := γ⁻¹
    let k := Λ^2*σ^2
    let P := 1-actualOuterNativePressureNormSquare γ Λ σ θ p
    let q := e ⬝ᵥ (A *ᵥ (p+θ))
    let n := e ⬝ᵥ (A *ᵥ e)
    HasDerivAt (fun t : ℝ=>e ⬝ᵥ (fun i=>actualOuterNativePressureRow γ Λ σ θ (p+t • e) i))
      (Real.sqrt γ.det*σ/Real.sqrt P*(n+k*q^2/P)) 0 := by
  intro A k P q n
  let a := p+θ
  let m := Real.sqrt γ.det*σ
  have k0 : 0<k := by dsimp only [k]; positivity
  have e₁ (t : ℝ) : (p+t • e)+θ=a+t • e := by dsimp only [a]; abel
  have e₂ (t : ℝ) : e ⬝ᵥ (A *ᵥ (a+t • e))=q+t*n := by
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul]
  have e₃ (t : ℝ) : (a+t • e) ⬝ᵥ (A *ᵥ (a+t • e))=
      (a ⬝ᵥ (A *ᵥ a))+2*t*q+t^2*n := by
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,smul_dotProduct,
      dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul]
    simp only [smul_eq_mul]
    rw [nativeOuterSymmetricMatrixPair_swaps A sym a e]
    change (a ⬝ᵥ (A *ᵥ a))+t*q+t*(q+t*n)=(a ⬝ᵥ (A *ᵥ a))+2*t*q+t^2*n
    ring
  have den (t : ℝ) : 1-actualOuterNativePressureNormSquare γ Λ σ θ (p+t • e)=
      P-2*(k*q)*t-(k*n)*t^2 := by
    unfold actualOuterNativePressureNormSquare P
    rw [e₁,e₃]
    change 1-k*((a ⬝ᵥ (A *ᵥ a))+2*t*q+t^2*n)=
      1-k*(a ⬝ᵥ (A *ᵥ a))-2*(k*q)*t-(k*n)*t^2
    ring
  have ray : (fun t : ℝ=>e ⬝ᵥ (fun i=>actualOuterNativePressureRow γ Λ σ θ (p+t • e) i))=
      graphFluxRay (m/k) P (k*q) (k*n) := by
    funext t
    have pair : (fun i=>actualOuterNativePressureRow γ Λ σ θ (p+t • e) i)=
        (Real.sqrt γ.det*(σ/Real.sqrt (1-actualOuterNativePressureNormSquare γ Λ σ θ (p+t • e)))) •
        (A *ᵥ (a+t • e)) := by
      funext i
      unfold actualOuterNativePressureRow
      rw [e₁]
      rfl
    rw [pair,dotProduct_smul,smul_eq_mul,e₂,den]
    unfold graphFluxRay m
    by_cases root : Real.sqrt (P-2*(k*q)*t-(k*n)*t^2)=0
    · simp only [root,div_zero,mul_zero,zero_mul]
    · field_simp [k0.ne',root]
  rw [ray]
  refine (graphFluxRay_hasDerivAt (m/k) P (k*q) (k*n) positive).congr_deriv ?_
  change m/k/Real.sqrt P*(k*n+(k*q)^2/P)=m/Real.sqrt P*(n+k*q^2/P)
  field_simp [k0.ne',positive.ne',(Real.sqrt_pos.mpr positive).ne']

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_native_pressure_same_slope_symbol