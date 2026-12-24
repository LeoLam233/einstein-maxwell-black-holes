import integration_tod3.PairedFluxTracefree
import integration_tod3.RecoveryScalarBranches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! C30R L5204–5231. Euclidean Killing cyclic derivatives and the
two same-Hessian mechanisms in the original round-cylinder branch. -/
namespace EMClassification.Tod3.Recovery

open EMClassification.Tod3.PairedGeometry
open scoped BigOperators

noncomputable section

/-- At a genuine flat chart, F(i,j,k) is the actual second derivative
∂i∂j X_k. These are the two differentiated local symmetry laws. -/
theorem flat_killing_second_jet_zero {ι : Type*} (F : ι→ι→ι→ℝ)
    (mixed : ∀ i j k,F i j k=F j i k)
    (kill : ∀ i j k,F i j k+F i k j=0) :
    ∀ i j k,F i j k=0 := by
  intro i j k
  have a := kill i j k
  have b := kill j i k
  have c := kill k i j
  rw [mixed j i k,mixed j k i] at b
  rw [mixed k i j] at c
  linarith only [a,b,c]

theorem rotation_form_norm_on_horizontal (E X : V3) (b : ℝ)
    (tangent : dot3 E X=0) :
    sq3 (b • E+cross3 E X)=(b^2+sq3 X)*sq3 E := by
  have q : sq3 (b • E+cross3 E X)=
      b^2*sq3 E+sq3 (cross3 E X)+2*b*dot3 E (cross3 E X) := by
    simp only [sq3,dot3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have w : dot3 E (cross3 E X)=0 := by
    simp [dot3,cross3]
    ring
  rw [q,w,cross3_Lagrange,tangent]
  ring

theorem conformally_scaled_rotation_norm (E X : V3) (b u C₀ : ℝ)
    (invar : b^2+sq3 X=C₀)
    (tangent : dot3 E X=0) :
    Real.exp (-2*u)*sq3 (Real.exp u • (b • E+cross3 E X))=C₀*sq3 E := by
  rw [sq3_smul,rotation_form_norm_on_horizontal E X b tangent,invar,pow_two]
  have e : Real.exp (-2*u)*(Real.exp u*Real.exp u)=1 := by
    rw [←Real.exp_add,←Real.exp_add, show -2*u+(u+u)=0 by ring,Real.exp_zero]
  rw [←mul_assoc,e,one_mul]

def rankU (E : V3) : M3 := fun i j=>E i*E j

def lineRicci (P : M3) (E : V3) : M3 :=
  fun i j => P i j-E i*E j+(if i=j then sq3 E else 0)

/-- If W_u is constant then P(E)=0. The same conformal Ricci formula
kills Ric(E); the physical Bochner divergence product then forces
the original Hessian, not only its E-contraction, to vanish. -/
theorem rotating_source_Hessian_zero (P : M3) (E : V3) (divP : V3) (divPE : ℝ)
    (pE : matrixAt P E=0)
    (hcomm : divP=matrixAt (lineRicci P E) E)
    (divzero : divPE=0)
    (productDiv : divPE=dot3 divP E+matrixSq P) : P=0 := by
  have R : matrixAt (lineRicci P E) E=matrixAt P E := by
    funext i
    fin_cases i <;> simp [matrixAt,lineRicci,sq3,dot3,Fin.sum_univ_succ] <;> ring
  rw [R,pE] at hcomm
  rw [hcomm,divzero] at productDiv
  have p2 : matrixSq P=0 := by
    simpa [dot3] using productDiv.symm
  funext i j
  have q : matrixSq P≥(P i j)^2 := by
    unfold matrixSq matrixDot
    have h₁ : (P i j)^2≤∑ k : Fin 3,P i k*P i k := by
      rw [pow_two]
      exact Finset.single_le_sum (fun k _=>mul_self_nonneg _) (Finset.mem_univ j)
    have h₂ : (∑ k : Fin 3,P i k*P i k)≤∑ l : Fin 3,∑ k : Fin 3,P l k*P l k :=
      Finset.single_le_sum (fun k _=>Finset.sum_nonneg fun l _=>mul_self_nonneg _) (Finset.mem_univ i)
    exact h₁.trans h₂
  change P i j=0
  nlinarith only [p2,q]

theorem static_source_Hessian_zero (P HessN : M3) (E : V3) (p N d₀ : ℝ)
    (p0 : 0<p) (n0 : 0<N) (d0 : 0<d₀) (inv : p^2-N^2=d₀^2)
    (hne : ∀ i j,HessN i j=p*P i j+N*E i*E j)
    (einstein : ∀ i j, lineRicci P E i j-HessN i j/N =
       (if i=j then sq3 E else 0)-2*E i*E j) :
    P=0 := by
  have gap := positive_gap p0 n0.le d0 inv
  funext i j
  change P i j=0
  have h := einstein i j
  rw [hne] at h
  unfold lineRicci at h
  field_simp [n0.ne'] at h
  have e : (N-p)*P i j=0 := by linarith only [h]
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr gap.ne)

#print axioms flat_killing_second_jet_zero
#print axioms conformally_scaled_rotation_norm
#print axioms rotating_source_Hessian_zero
#print axioms static_source_Hessian_zero

end
end EMClassification.Tod3.Recovery
