import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2
import TOD4_LEVI_TABLE_R3

open scoped Matrix BigOperators
namespace EMClassification.Tod4
noncomputable section

private theorem physicalEpsilonReverseFirstTwo (i j k l : Ix4) :
    leviCivita j i k l = -leviCivita i j k l := by
  let u : Ix4 → Ix4 := ![i,j,k,l]
  let q : Equiv.Perm Ix4 := Equiv.swap 0 1
  have h := leviSlots_reindex u q
  have h0 : q 0 = 1 := Equiv.swap_apply_left _ _
  have h1 : q 1 = 0 := Equiv.swap_apply_right _ _
  have h2 : q 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h3 : q 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hq : q.sign = -1 := Equiv.Perm.sign_swap (by decide : (0:Ix4) ≠ 1)
  unfold leviSlots at h
  simp only [h0,h1,h2,h3,hq] at h
  simpa [u] using h

/-- The actual (signed) Hodge dual is alternating in every native slot
with no assumptions on the auxiliary coordinate arrays. -/
theorem other_end_actual_physical_point_dual_is_alternating (G F : FourMatrix) (s : ℝ) (i j : Ix4) :
    physicalPointDual G F s i j = -physicalPointDual G F s j i := by
  unfold physicalPointDual signedHodgeMatrix
  simp only [physicalEpsilonReverseFirstTwo j i,neg_mul,Finset.sum_neg_distrib,mul_neg]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.other_end_actual_physical_point_dual_is_alternating