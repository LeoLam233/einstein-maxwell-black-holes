import TOD4_HORIZONTAL_CONTACT_ACTUAL_GENERAL_WEAK_R6
import TOD4_HORIZONTAL_CONTACT_ACTUAL_PHYSICAL_SOURCE_R3
import TOD4_HORIZONTAL_CONTACT_ACTUAL_GRADIENT_READ_R2
import TOD6_HORIZON_UNIFORM_ELLIPTIC
import TOD6_HORIZON_FINITE_FAMILY_COMPACT_BOUND

/-! The actual principal coefficient is ρh⁻¹/(2N). On every compact
subchart its ellipticity and the coefficient prices follow from
the same oriented orthonormal horizontal metric and the same q. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix Tod3.PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section

theorem actualContact_inverse_positive_from_frame
    (h E : Matrix Ix3 Ix3 ℝ) (hE : IsUnit E.det) (hGram : E.transpose*h*E=1)
    (u : SpaceModel) (hu : u≠0) :
    0<∑ i : Ix3,(∑ j : Ix3,h⁻¹ i j*u j)*u i := by
  let a : Ix3→ℝ := fun i=>u i
  let v := E.transpose *ᵥ a
  have ha : a≠0 := by
    intro hz
    apply hu
    ext i
    exact congrFun hz i
  have hdet : IsUnit E.transpose.det := by rwa [Matrix.det_transpose]
  have hv : v≠0 := by
    intro h0
    have C := congrArg (fun z=>E.transpose⁻¹ *ᵥ z) h0
    change E.transpose⁻¹ *ᵥ (E.transpose *ᵥ a)=E.transpose⁻¹ *ᵥ 0 at C
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hdet,Matrix.one_mulVec,Matrix.mulVec_zero] at C
    exact ha C
  have hv₀ : ∃ i,v i≠0 := by
    by_contra! hn
    exact hv (funext hn)
  obtain ⟨i,hi⟩ := hv₀
  have hh : 0<∑ j : Ix3,(v j)^2 :=
    (sq_pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (f:=fun j : Ix3=>(v j)^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i))
  have read : (∑ j : Ix3,(v j)^2)=∑ j : Ix3,(∑ k : Ix3,h⁻¹ j k*u k)*u j := by
    have H := actualContact_writtenDq_square h E hE hGram a
    change sq3 v=a ⬝ᵥ (h⁻¹ *ᵥ a) at H
    have hh₀ : sq3 v=∑ j : Ix3,(v j)^2 := by simp [sq3,dot3,Fin.sum_univ_succ,pow_two,add_assoc]
    rw [hh₀] at H
    refine H.trans ?_
    unfold dotProduct Matrix.mulVec
    exact Finset.sum_congr rfl (fun j _=>mul_comm _ _)
  rwa [read] at hh

theorem actualContact_principal_elliptic_on_compact
    (h : SpaceModel→Matrix Ix3 Ix3 ℝ) (ρ N : SpaceModel→ℝ) (K : Set SpaceModel)
    (hK : IsCompact K) (hρ : ContinuousOn ρ K) (hN : ContinuousOn N K)
    (hρ0 : ∀ x∈K,0<ρ x) (hN0 : ∀ x∈K,0<N x)
    (hhI : ∀ i j,ContinuousOn (fun x=>(h x)⁻¹ i j) K)
    (hFrame : ∀ x∈K,∃ E : Matrix Ix3 Ix3 ℝ,IsUnit E.det ∧ E.transpose*h x*E=1) :
    ∃ c>0,∀ x∈K,∀ a : SpaceModel,c*‖a‖^2≤
      ∑ i : Ix3,(∑ j : Ix3,actualContactPrincipalMatrix (actualHorizontalInverseMetric h) ρ N x i j*a j)*a i := by
  let A := actualContactPrincipalMatrix (actualHorizontalInverseMetric h) ρ N
  let Q := fun p : SpaceModel × SpaceModel=>∑ i : Ix3,(∑ j : Ix3,A p.1 i j*p.2 j)*p.2 i
  have hA (i j : Ix3) : ContinuousOn (fun x=>A x i j) K := by
    exact (hρ.div (continuousOn_const.mul hN) (fun x hx=>mul_ne_zero (by norm_num) (hN0 x hx).ne')).mul (hhI i j)
  have P (i : Ix3) : Continuous (fun a : SpaceModel=>a i) := by
    let L : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
    exact L.continuous
  refine horizon_graph_uniform_positive_on_compact hK Q ?_ ?_ ?_
  · exact continuousOn_finsetSum _ (fun i _=>
      (continuousOn_finsetSum _ (fun j _=>((hA i j).comp continuous_fst.continuousOn
        (fun x hx=>hx.1)).mul ((P j).comp continuous_snd).continuousOn)).mul
      ((P i).comp continuous_snd).continuousOn)
  · intro x hx a ha
    have ha₀ : a≠0 := by
      intro e
      rw [e,norm_zero] at ha
      exact zero_ne_one ha
    obtain ⟨E,hE,hGram⟩ := hFrame x hx
    have hp := actualContact_inverse_positive_from_frame (h x) E hE hGram a ha₀
    have hm : (ρ x/(2*N x))*(∑ i : Ix3,(∑ j : Ix3,(h x)⁻¹ i j*a j)*a i)=Q (x,a) := by
      simp only [Q,A,actualContactPrincipalMatrix,actualHorizontalInverseMetric,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _=>by ring)
    rw [←hm]
    exact mul_pos (div_pos (hρ0 x hx) (mul_pos (by norm_num) (hN0 x hx))) hp
  · intro x _ r a
    simp only [Q,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _=>by ring)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualContact_inverse_positive_from_frame
#print axioms EMClassification.Tod4.actualContact_principal_elliptic_on_compact