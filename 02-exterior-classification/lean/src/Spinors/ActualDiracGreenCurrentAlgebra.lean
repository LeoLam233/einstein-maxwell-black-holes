import integration_tod3.SpinActualInfinitesimalRotationLift
import integration_tod3.SpinActualDiracScalarRead

/-! Exact Hermitian Green current of the original, untwisted Dirac
operator. The connection term and the same volume divergence enter
with opposite signs. The remaining geometric receipt is the actual
coframe divergence, not an imposed adjoint convention. -/
namespace EMClassification.Tod3.SpinClifford
open scoped BigOperators
noncomputable section

theorem actual_clV_pair_skew (V : Tangent) (z w : Spin) :
    hRe (clV V z) w= -hRe z (clV V w) := by spin_components

theorem actual_spin_pair_add_left (u v w : Spin) : hRe (u+v) w=hRe u w+hRe v w := by
  spin_components

theorem actual_spin_pair_sum_left {I : Type*} (S : Finset I) (u : I→Spin) (w : Spin) :
    hRe (∑ i∈S,u i) w=∑ i∈S,hRe (u i) w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hRe]
  | @insert a S ha IH => simp only [Finset.sum_insert ha,actual_spin_pair_add_left,IH]

def actualDiracCurrentCovector (z w : Spin) : Tangent→ₗ[ℝ]ℝ where
  toFun v := hRe (clV v z) w
  map_add' u v := by spin_components
  map_smul' r u := by
    change hRe (clV (r • u) z) w=r*hRe (clV u z) w
    spin_components

theorem actual_dirac_connection_pair_difference (V a : Tangent) (z w dz dw : Spin) :
    hRe (clV V (dz+writtenSpinConnection a z)) w-
      hRe z (clV V (dw+writtenSpinConnection a w)) =
      hRe (clV V dz) w+hRe (clV V z) dw-
        actualDiracCurrentCovector z w (actualRotationAction a V) := by
  unfold actualDiracCurrentCovector writtenSpinConnection actualRotationAction
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  spin_components

def actualCovariantDiracJet (V a : Fin 3→Tangent) (z : Spin) (dz : Fin 3→Spin) : Spin :=
  ∑ i,clV (V i) (dz i+writtenSpinConnection (a i) z)

theorem actual_weighted_formal_Dirac_current
    (ρ : ℝ) (dρ : Fin 3→ℝ) (V dV a : Fin 3→Tangent) (z w : Spin)
    (dz dw : Fin 3→Spin)
    (balance : (∑ i,(dρ i • V i+ρ • dV i+ρ • actualRotationAction (a i) (V i)))=0) :
    (∑ i,(dρ i*hRe (clV (V i) z) w+
      ρ*(hRe (clV (dV i) z) w+hRe (clV (V i) (dz i)) w+hRe (clV (V i) z) (dw i)))) =
      ρ*(hRe (actualCovariantDiracJet V a z dz) w-hRe z (actualCovariantDiracJet V a w dw)) := by
  let J := actualDiracCurrentCovector z w
  have JB : (∑ i,(dρ i*J (V i)+ρ*J (dV i)+ρ*J (actualRotationAction (a i) (V i))))=0 := by
    have E := congrArg (fun t : Tangent=>J t) balance
    simpa only [map_sum,map_add,map_smul,smul_eq_mul,map_zero] using E
  have N (i : Fin 3) : dρ i*hRe (clV (V i) z) w+
      ρ*(hRe (clV (dV i) z) w+hRe (clV (V i) (dz i)) w+hRe (clV (V i) z) (dw i)) =
      ρ*(hRe (clV (V i) (dz i+writtenSpinConnection (a i) z)) w-
        hRe z (clV (V i) (dw i+writtenSpinConnection (a i) w)))+
      (dρ i*J (V i)+ρ*J (dV i)+ρ*J (actualRotationAction (a i) (V i))) := by
    rw [actual_dirac_connection_pair_difference]
    change _=ρ*(hRe (clV (V i) (dz i)) w+hRe (clV (V i) z) (dw i)-
      J (actualRotationAction (a i) (V i)))+_
    change dρ i*J (V i)+ρ*(J (dV i)+hRe (clV (V i) (dz i)) w+hRe (clV (V i) z) (dw i))=_
    ring
  simp_rw [N]
  rw [Finset.sum_add_distrib,JB,add_zero,actualCovariantDiracJet,actualCovariantDiracJet,
    actual_spin_pair_sum_left,hRe_sum_right,←Finset.sum_sub_distrib,←Finset.mul_sum]

#print axioms actual_dirac_connection_pair_difference
#print axioms actual_weighted_formal_Dirac_current
end
end EMClassification.Tod3.SpinClifford
