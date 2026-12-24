import TOD4_HODGE_ONE_DETERMINANT_R3
import TOD4_LEVI_TABLE_R3

/-! Exact coordinate expansion of the same signed Hodge three-form.
The determinant rule is matched to the actual epsilon on every axis. -/
namespace EMClassification.Tod4
open Tod3.StationaryTransform
open scoped BigOperators Matrix
noncomputable section

def signedStarOneAxis (g : FourMatrix) (s : ℝ) (u : RealSlots) (i j k : Ix4) : ℝ :=
  (s * Real.sqrt (-g.det)) * ∑ a : Ix4, leviCivita a i j k * (g⁻¹ *ᵥ u) a

theorem actualSignedStarOne_expand (g : FourMatrix) (s : ℝ) (u v w z : RealSlots) :
    signedStarOneEval g s u v w z =
      ∑ i : Ix4, ∑ j : Ix4, ∑ k : Ix4, v i*w j*z k*signedStarOneAxis g s u i j k := by
  let q := g⁻¹ *ᵥ u
  let J := volumeColumns q v w z
  let ρ := s * Real.sqrt (-g.det)
  have hSample : sampledColumns J 0 1 2 3 = J := by
    ext a b
    fin_cases b <;> rfl
  have hDet : J.det = ∑ a : Ix4, ∑ i : Ix4, ∑ j : Ix4, ∑ k : Ix4,
      leviCivita a i j k*q a*v i*w j*z k := by
    rw [← hSample,← actual_volume_determinant J 0 1 2 3]
    rfl
  change ρ * J.det = _
  rw [hDet,sum_four_rotation (fun i j k a => leviCivita a i j k*q a*v i*w j*z k)]
  simp only [signedStarOneAxis,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro a _
  unfold ρ q
  ring

theorem actualSignedStarOne_axis (g : FourMatrix) (s : ℝ) (u : RealSlots) (i j k : Ix4) :
    signedStarOneEval g s u (axisSlots i) (axisSlots j) (axisSlots k) =
      signedStarOneAxis g s u i j k :=
  signedStarOneAxis_physical g s u i j k

theorem epsilon_swap_middle (a i j k : Ix4) :
    leviCivita a j i k = -leviCivita a i j k := by
  have h := leviSlots_reindex (![a,i,j,k] : Ix4 → Ix4) (Equiv.swap (1 : Ix4) 2)
  simpa [leviSlots,Equiv.swap_apply_def,Equiv.Perm.sign_swap] using h

theorem epsilon_swap_last (a i j k : Ix4) :
    leviCivita a i k j = -leviCivita a i j k := by
  have h := leviSlots_reindex (![a,i,j,k] : Ix4 → Ix4) (Equiv.swap (2 : Ix4) 3)
  simpa [leviSlots,Equiv.swap_apply_def,Equiv.Perm.sign_swap] using h

theorem signedStarOneAxis_swap_first (g : FourMatrix) (s : ℝ) (u : RealSlots) (i j k : Ix4) :
    signedStarOneAxis g s u j i k = -signedStarOneAxis g s u i j k := by
  simp only [signedStarOneAxis,epsilon_swap_middle _ i j k,neg_mul,Finset.sum_neg_distrib,mul_neg]

theorem signedStarOneAxis_swap_second (g : FourMatrix) (s : ℝ) (u : RealSlots) (i j k : Ix4) :
    signedStarOneAxis g s u i k j = -signedStarOneAxis g s u i j k := by
  simp only [signedStarOneAxis,epsilon_swap_last _ i j k,neg_mul,Finset.sum_neg_distrib,mul_neg]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualSignedStarOne_expand
#print axioms EMClassification.Tod4.actualSignedStarOne_axis
#print axioms EMClassification.Tod4.signedStarOneAxis_swap_first
#print axioms EMClassification.Tod4.signedStarOneAxis_swap_second
