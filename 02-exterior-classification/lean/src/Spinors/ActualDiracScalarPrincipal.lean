import integration_tod3.SpinClifford

/-! C30R L5022–5027: in an arbitrary written chart the square
of the actual two-component Dirac operator has the scalar
principal symbol. The columns here are the same true inverse-frame
coefficients, so their Gram matrix is the chart inverse metric.
The Hessian is symmetric because these are coordinate derivatives. -/
namespace EMClassification.Tod3.SpinClifford
open scoped BigOperators
noncomputable section

theorem clifford_covector_anticommutator (v w : Tangent) (z : Spin) :
    clV v (clV w z)+clV w (clV v z)=(-2*(dot v w:ℂ)) • z := by
  funext k
  fin_cases k <;> apply Complex.ext <;> spin_components

def actualSpinPrincipalSquare (V : Fin 3→Tangent) (N : Fin 3→Fin 3→Spin) : Spin :=
  ∑ i,∑ j,clV (V i) (clV (V j) (N i j))

def actualSpinScalarPrincipal (V : Fin 3→Tangent) (N : Fin 3→Fin 3→Spin) : Spin :=
  ∑ i,∑ j,(dot (V i) (V j):ℂ) • N i j

theorem actual_spin_dirac_square_scalar_principal (V : Fin 3→Tangent) (N : Fin 3→Fin 3→Spin)
    (sym : ∀ i j,N i j=N j i) :
    actualSpinPrincipalSquare V N = -actualSpinScalarPrincipal V N := by
  let L := fun i j=>clV (V i) (clV (V j) (N i j))
  let S := actualSpinPrincipalSquare V N
  let P := actualSpinScalarPrincipal V N
  have sw : (∑ i,∑ j,L j i)=S := by
    unfold S actualSpinPrincipalSquare
    change (∑ i,∑ j,L j i)=(∑ i,∑ j,L i j)
    exact Finset.sum_comm
  have amt (i j : Fin 3) : L i j+L j i=(-2*(dot (V i) (V j):ℂ)) • N i j := by
    change clV (V i) (clV (V j) (N i j))+clV (V j) (clV (V i) (N j i))=_
    rw [sym j i]
    exact clifford_covector_anticommutator (V i) (V j) (N i j)
  have dbl : S+S=(-2:ℂ) • P := by
    calc
      S+S = (∑ i,∑ j,L i j)+(∑ i,∑ j,L j i) := congrArg (fun x : Spin=>S+x) sw.symm
      _ = (∑ i,∑ j,(L i j+L j i)) := by simp only [Finset.sum_add_distrib]
      _ = (∑ i,∑ j,(-2*(dot (V i) (V j):ℂ)) • N i j) := by simp only [amt]
      _ = (-2:ℂ) • P := by
        unfold P actualSpinScalarPrincipal
        simp only [Finset.smul_sum,smul_smul]
  rw [←two_smul ℂ S] at dbl
  have Q := congrArg (fun X : Spin=>(1/2:ℂ) • X) dbl
  change S=-P
  have h₁ : ((1/2:ℂ)*2)=1 := by norm_num
  have h₂ : ((1/2:ℂ)*(-2))=-1 := by norm_num
  simpa only [smul_smul,h₁,h₂,one_smul,neg_one_smul] using Q

#print axioms clifford_covector_anticommutator
#print axioms actual_spin_dirac_square_scalar_principal
end
end EMClassification.Tod3.SpinClifford

