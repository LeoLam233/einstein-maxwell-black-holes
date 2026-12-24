import TOD4_LEVI_TABLE_R3
import TOD4_HODGE_MATRIX_NATURALITY_R2

/-! Read the five physical Hodge rows, applying the orientation
table before multiplying by the non-prescribed volume factor. -/
namespace EMClassification
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 3900000

theorem norm_signed_hodge_time_rows (N : ℝ) (W : Tod4.FourMatrix) :
    Tod4.signedHodgeMatrix N W 0 1=(N/2)*(W 2 3-W 3 2) ∧
    Tod4.signedHodgeMatrix N W 0 2=(N/2)*(-W 1 3+W 3 1) ∧
    Tod4.signedHodgeMatrix N W 0 3=(N/2)*(W 1 2-W 2 1) := by
  have h₁ : (∑a:Ix4,∑b:Ix4,leviCivita 0 1 a b*W a b)=W 2 3-W 3 2 := by
    norm_num [Fin.sum_univ_succ,Tod4.LeviTable.eps_eq02,Tod4.LeviTable.eps_eq03,
      Tod4.LeviTable.eps_eq12,Tod4.LeviTable.eps_eq13,Tod4.LeviTable.eps_eq23,
      Tod4.LeviTable.eps0123,Tod4.LeviTable.eps0132,sub_eq_add_neg]
  have h₂ : (∑a:Ix4,∑b:Ix4,leviCivita 0 2 a b*W a b)= -W 1 3+W 3 1 := by
    norm_num [Fin.sum_univ_succ,Tod4.LeviTable.eps_eq02,Tod4.LeviTable.eps_eq03,
      Tod4.LeviTable.eps_eq12,Tod4.LeviTable.eps_eq13,Tod4.LeviTable.eps_eq23,
      Tod4.LeviTable.eps0213,Tod4.LeviTable.eps0231]
  have h₃ : (∑a:Ix4,∑b:Ix4,leviCivita 0 3 a b*W a b)=W 1 2-W 2 1 := by
    norm_num [Fin.sum_univ_succ,Tod4.LeviTable.eps_eq02,Tod4.LeviTable.eps_eq03,
      Tod4.LeviTable.eps_eq12,Tod4.LeviTable.eps_eq13,Tod4.LeviTable.eps_eq23,
      Tod4.LeviTable.eps0312,Tod4.LeviTable.eps0321,sub_eq_add_neg]
  exact ⟨congrArg ((N/2)* ·) h₁,congrArg ((N/2)* ·) h₂,congrArg ((N/2)* ·) h₃⟩

theorem norm_signed_hodge_transverse_space_rows (N : ℝ) (W : Tod4.FourMatrix) :
    Tod4.signedHodgeMatrix N W 1 2=(N/2)*(W 0 3-W 3 0) ∧
    Tod4.signedHodgeMatrix N W 1 3=(N/2)*(-W 0 2+W 2 0) := by
  have h₁ : (∑a:Ix4,∑b:Ix4,leviCivita 1 2 a b*W a b)=W 0 3-W 3 0 := by
    norm_num [Fin.sum_univ_succ,Tod4.LeviTable.eps_eq02,Tod4.LeviTable.eps_eq03,
      Tod4.LeviTable.eps_eq12,Tod4.LeviTable.eps_eq13,Tod4.LeviTable.eps_eq23,
      Tod4.LeviTable.eps1203,Tod4.LeviTable.eps1230,sub_eq_add_neg]
  have h₂ : (∑a:Ix4,∑b:Ix4,leviCivita 1 3 a b*W a b)= -W 0 2+W 2 0 := by
    norm_num [Fin.sum_univ_succ,Tod4.LeviTable.eps_eq02,Tod4.LeviTable.eps_eq03,
      Tod4.LeviTable.eps_eq12,Tod4.LeviTable.eps_eq13,Tod4.LeviTable.eps_eq23,
      Tod4.LeviTable.eps1302,Tod4.LeviTable.eps1320]
  exact ⟨congrArg ((N/2)* ·) h₁,congrArg ((N/2)* ·) h₂⟩

end
end EMClassification
#print axioms EMClassification.norm_signed_hodge_time_rows
#print axioms EMClassification.norm_signed_hodge_transverse_space_rows

