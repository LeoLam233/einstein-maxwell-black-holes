import TOD4_GRAPH_ACTUAL_ADAPTED_SYMBOL_INDUCED_INVERSE_R4
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SAME_INDUCED_INVERSE_IS_POSITIVE_R2

/-! A negative inverse time slot is the timelike conormal
condition. In the same Lorentz field it gives positivity of the
actual induced bottom block (not just a positive determinant). -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped BigOperators
noncomputable section

def actualFillingPair4 (K : Matrix Ix4 Ix4 ℝ) (u v : SpaceTimeModel) : ℝ :=
  ∑ i : Ix4,(∑ j : Ix4,K i j*u j)*v i

theorem actualFilling_adapted_spatial_positive_from_same_Lorentz_conormal
    (K : Matrix Ix4 Ix4 ℝ) (d : IsUnit K.det) (P : 0< -(K⁻¹ 0 0))
    (J : SpaceTimeModel→SpaceTimeModel) (Ji : Injective J) (J₀ : J 0=0)
    (Jread : ∀ u v,actualFillingPair4 K u v=graphMinkowskiPair (J u) (J v))
    (v : SpaceModel) (V : v≠0) :
    0<(∑ i : Ix3,∑ j : Ix3,actualFillingAdaptedSpatialMetric K i j*v j*v i) := by
  let r := Real.sqrt (-(K⁻¹ 0 0))
  have r₀ : r≠0 := (Real.sqrt_pos.2 P).ne'
  have r₂ : r^2= -(K⁻¹ 0 0) := Real.sq_sqrt P.le
  let n : SpaceTimeModel := WithLp.toLp 2 (fun i=>K⁻¹ i 0/r)
  let w : SpaceTimeModel := WithLp.toLp 2 (Fin.cases 0 (fun i=>v i))
  have N (i : Ix4) : (∑ j : Ix4,K i j*n j)=(1:Matrix Ix4 Ix4 ℝ) i 0/r := by
    change (∑ j : Ix4,K i j*(K⁻¹ j 0/r))=_
    simp_rw [←mul_div_assoc]
    rw [←Finset.sum_div,←Matrix.mul_apply,Matrix.mul_nonsing_inv K d]
  have nUnit : actualFillingPair4 K n n= -1 := by
    rw [actualFillingPair4,Fin.sum_univ_succ]
    simp_rw [N]
    simp only [Matrix.one_apply,Fin.succ_ne_zero,ite_false,ite_true,zero_div,zero_mul,Finset.sum_const_zero,add_zero]
    change 1/r*(K⁻¹ 0 0/r)= -1
    have P' : K⁻¹ 0 0= -(r*r) := by nlinarith only [r₂]
    rw [P']
    field_simp [r₀]
  have nOrth : actualFillingPair4 K n w=0 := by
    rw [actualFillingPair4,Fin.sum_univ_succ]
    simp_rw [N]
    change ((1:Matrix Ix4 Ix4 ℝ) 0 0/r)*0+
      (∑ i : Ix3,((1:Matrix Ix4 Ix4 ℝ) i.succ 0/r)*v i)=0
    simp [Fin.succ_ne_zero]
  have wne : J w≠0 := by
    intro E
    have W : w=0 := Ji (E.trans J₀.symm)
    apply V
    apply PiLp.ext
    intro i
    have S := congrArg (fun a : SpaceTimeModel=>a i.succ) W
    exact S
  have pos := actualGraph_minkowski_orthogonal_to_unit_timelike_positive (J n) (J w)
    ((Jread n n).symm.trans nUnit) ((Jread n w).symm.trans nOrth) wne
  rw [←Jread w w] at pos
  convert pos using 1
  unfold actualFillingPair4
  conv_rhs => rw [Fin.sum_univ_succ]
  change _ = (∑ j : Ix4,K 0 j*w j)*0+(∑ i : Ix3,(∑ j : Ix4,K i.succ j*w j)*v i)
  rw [mul_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Fin.sum_univ_succ]
  change (∑ j : Ix3,K i.succ j.succ*v j*v i)=
    (K i.succ 0*0+∑ j : Ix3,K i.succ j.succ*v j)*v i
  rw [mul_zero,zero_add,Finset.sum_mul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_adapted_spatial_positive_from_same_Lorentz_conormal
