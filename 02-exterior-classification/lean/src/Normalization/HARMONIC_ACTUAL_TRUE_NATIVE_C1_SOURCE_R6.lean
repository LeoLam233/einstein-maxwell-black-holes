import TOD2_NORM_HARMONIC_ACTUAL_STATIONARY_DENSITY_NATIVE_R3
import TOD2_NORM_HARMONIC_ACTUAL_RELATIVE_END_DET_R3
import TOD2_NORM_HARMONIC_ACTUAL_FOUR_NATIVE_CORRECTIONS

/-! The real stationary physical drift and right-hand sides have
the same first-order long-range source weights. No independent
asymptotic hypothesis about a source is needed. -/
namespace EMClassification
open Set Filter Tod4 TopologicalSpace
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

def NormActualOriginalC1EndPrice
    (f:SpaceModel→ℝ) (O:Set SpaceModel) (p C:ℝ) : Prop :=
  ∀x∈O,|f x|≤C*normHarmonicRadius x^(-p) ∧
    ‖fderiv ℝ f x‖≤C*normHarmonicRadius x^(-p-1)

theorem norm_actual_original_density_produces_native_zeroth_and_all_drift
    (A:SpaceModel→Matrix Ix4 Ix4 ℝ) (A₀:Matrix Ix4 Ix4 ℝ)
    (O:Opens SpaceModel) (δ C:ℝ) (C0:0≤C)
    (S:∀i j:Ix4,ContDiffOn ℝ ∞ (fun y=>A y i j) O)
    (W:∀i j:Ix4,NormActualRelativeEndTwoJet (fun y=>A y i j) (A₀ i j) O δ C)
    (I:∀i j:Ix3,A₀ i.succ j.succ=(if i=j then 1 else 0)) :
    let M:=1+∑k:Ix3,‖normActualEuclideanAxisProjection k‖
    (∀i j:Ix3,ContDiffOn ℝ ∞ (fun y=>normOriginalStationaryFluxSecond A y i j) O ∧
      NormActualOriginalC1EndPrice (fun y=>normOriginalStationaryFluxSecond A y i j) O δ (C*M)) ∧
    (∀j:Ix4,ContDiffOn ℝ ∞ (fun y=>normOriginalStationaryFluxDrift A y j) O ∧
      NormActualOriginalC1EndPrice (fun y=>normOriginalStationaryFluxDrift A y j) O (1+δ) (3*C*M)) := by
  intro M
  let t := ∑k:Ix3,‖normActualEuclideanAxisProjection k‖
  have t0 : 0≤t := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have M1 : 1≤M := le_add_of_nonneg_right t0
  have tM : t≤M := by unfold M t;linarith only
  refine ⟨?_,?_⟩
  · intro i j
    refine ⟨(S i.succ j.succ).sub contDiffOn_const,fun x X=>?_⟩
    have Q := W i.succ j.succ x X
    let u:=fun y=>normOriginalStationaryFluxSecond A y i j
    have E (k:Ix3) : graphDir (endUnitAxis k) u x=graphDir (endUnitAxis k) (fun y=>A y i.succ j.succ) x := by
      have Y : DifferentiableAt ℝ (fun y=>A y i.succ j.succ) x := Q.reg.differentiableAt (by norm_num)
      have D := (Y.hasFDerivAt.sub (hasFDerivAt_const (c:=(if i=j then 1 else 0:ℝ)) x)).fderiv
      change fderiv ℝ ((fun y=>A y i.succ j.succ)-(fun _:SpaceModel=>(if i=j then 1 else 0:ℝ))) x
        (endUnitAxis k)=fderiv ℝ (fun y=>A y i.succ j.succ) x (endUnitAxis k)
      rw [D,sub_zero]
    have H (k:Ix3) : |graphDir (endUnitAxis k) u x|≤C*normHarmonicRadius x^(-1-δ) := by
      rw [E k]
      exact Q.first k
    have D := norm_actual_anchored_correction_gradient_CLM_price u (1+δ) C x
      (by simpa only [show -(1+δ)= -1-δ by ring] using H)
    refine ⟨?_,?_⟩
    · change |A x i.succ j.succ-(if i=j then 1 else 0)|≤_
      rw [←I i j]
      exact Q.value.trans (mul_le_mul_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left M1 C0)
        (Real.rpow_nonneg (norm_harmonic_radius_positive x).le _))
    · calc
        _≤C*normHarmonicRadius x^(-(1+δ))*t := D
        _≤C*normHarmonicRadius x^(-(1+δ))*M := mul_le_mul_of_nonneg_left tM (by exact mul_nonneg C0 (Real.rpow_nonneg (norm_harmonic_radius_positive x).le _))
        _=_ := by rw [show -(1+δ)= -δ-1 by ring];ring
  · intro j
    let b:=fun y=>normOriginalStationaryFluxDrift A y j
    have C₁ (i:Ix3) : ContDiffOn ℝ ∞
        (graphDir (endUnitAxis i) (fun y=>A y i.succ j)) O :=
      ((S i.succ j).fderiv_of_isOpen O.isOpen (by simp)).clm_apply contDiffOn_const
    refine ⟨ContDiffOn.sum (fun i _=>C₁ i),fun x X=>?_⟩
    have B (i:Ix3) : |graphDir (endUnitAxis i) (fun y=>A y i.succ j) x|≤
        C*normHarmonicRadius x^(-1-δ) := (W i.succ j x X).first i
    have E (k:Ix3) : graphDir (endUnitAxis k) b x=
        ∑i:Ix3,graphDir (endUnitAxis k) (graphDir (endUnitAxis i) (fun y=>A y i.succ j)) x := by
      change normActualOrdinaryPartial (fun y=>∑ i:Ix3,graphDir (endUnitAxis i) (fun y=>A y i.succ j) y)
        (endUnitAxis k) x=_
      rw [norm_actual_partial_finite_sum Finset.univ _ x _ (fun i _=>
        ((C₁ i x X).contDiffAt (O.isOpen.mem_nhds X)).differentiableAt (by simp))]
      rfl
    have H (k:Ix3) : |graphDir (endUnitAxis k) b x|≤(3*C)*normHarmonicRadius x^(-(2+δ)) := by
      rw [E k]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have J := Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset Ix3))=>(W i.succ j x X).second i k)
      exact J.trans_eq (by simp only [Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul,
        Nat.cast_ofNat,show -(2+δ)= -2-δ by ring];ring)
    have P := norm_actual_anchored_correction_gradient_CLM_price b (2+δ) (3*C) x H
    refine ⟨?_,?_⟩
    · change |∑i:Ix3,graphDir (endUnitAxis i) (fun y=>A y i.succ j) x|≤_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _=>B i)).trans ?_)
      simp only [Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul,Nat.cast_ofNat,
        show -(1+δ)= -1-δ by ring]
      exact (le_mul_of_one_le_right (mul_nonneg (by norm_num : (0:ℝ)≤3) (mul_nonneg C0 (Real.rpow_nonneg (norm_harmonic_radius_positive x).le _))) M1).trans_eq (by ring)
    · calc
        _≤(3*C)*normHarmonicRadius x^(-(2+δ))*t := P
        _≤(3*C)*normHarmonicRadius x^(-(2+δ))*M := mul_le_mul_of_nonneg_left tM (mul_nonneg (mul_nonneg (by norm_num) C0) (Real.rpow_nonneg (norm_harmonic_radius_positive x).le _))
        _=_ := by rw [show -(2+δ)= -(1+δ)-1 by ring];ring

end
end EMClassification
#print axioms EMClassification.norm_actual_original_density_produces_native_zeroth_and_all_drift
