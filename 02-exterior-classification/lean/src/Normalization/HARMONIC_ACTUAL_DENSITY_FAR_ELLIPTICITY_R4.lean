import integration_tod3.SpinActualLocalSmoothVariationalScalar
import TOD2_NORM_HARMONIC_ORIGINAL_GAMMA_NATIVE_OPERATOR_R3

/-! A single positive ellipticity margin for the actual density
on the entire far chart, from its original component falloff.
The estimate is insensitive to which shrinking regularity ball
is used after solving the coordinate equations. -/
namespace EMClassification
open EMClassification.Tod3.SpinWeak Tod4
open scoped BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_density_close_identity_uniform_ellipticity
    (A:Ix3→Ix3→ℝ) (M:∀i j,|A i j-(if i=j then 1 else 0)|≤1/6)
    (v:Ix3→ℝ) : (1/2:ℝ)*writtenEllipticNorm v≤writtenEllipticEnergy A v := by
  let I := fun i j:Ix3=>if i=j then (1:ℝ) else 0
  have D (i j:Ix3) : I i j*v i*v j-(v i^2+v j^2)/12≤A i j*v i*v j := by
    have T : |(I i j-A i j)*v i*v j|≤(v i^2+v j^2)/12 := by
      rw [abs_mul,abs_mul,abs_sub_comm]
      have P := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (M i j) (abs_nonneg (v i)))
        (abs_nonneg (v j))
      have Q : |v i| *|v j|≤(v i^2+v j^2)/2 := by
        nlinarith only [sq_nonneg (|v i|-|v j|),sq_abs (v i),sq_abs (v j)]
      exact P.trans (by linarith only [Q])
    have E := (le_abs_self ((I i j-A i j)*v i*v j)).trans T
    nlinarith only [E]
  have H := Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset Ix3))=>
      Finset.sum_le_sum (fun j (_:j∈(Finset.univ:Finset Ix3))=>D i j))
  change _≤∑i:Ix3,∑j:Ix3,A i j*v i*v j
  refine le_trans ?_ H
  simp only [I,writtenEllipticNorm,Fin.sum_univ_three]
  norm_num
  ring_nf
  exact le_rfl

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_density_close_identity_uniform_ellipticity
