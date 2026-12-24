import TOD2_NORM_TWIST_FRAME_BLOCK_R4
import TOD2_NORM_TWIST_HODGE_ROWS_R5

/-! The time contraction of the actual pointwise Hodge dual of
dT-flat in the oriented stationary frame. The field supplied to
the dual is the same two-form, not a redefined physical twist. -/
namespace EMClassification
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 3700000

theorem norm_actual_twist_hodge_values (N f β a g₁ g₂ d c₁ c₂ : ℝ)
    (hn : 0<N) (eq : N^2=f+β^2) :
    let FF := normTwistTwoForm a g₁ g₂ d c₁ c₂
    let GG := normTwistGram f β
    let W := Tod4.physicalPointDual GG FF 1
    W 0 1=N*d ∧ W 0 2=-(N⁻¹*(β*g₂+f*c₂)) ∧
      W 0 3=N⁻¹*(β*g₁+f*c₁) := by
  dsimp only
  unfold Tod4.physicalPointDual
  rw [norm_twist_actual_frame_volume N f β hn eq,one_mul]
  obtain ⟨x,y,z⟩ := norm_signed_hodge_time_rows N
    (((normTwistGram f β)⁻¹*normTwistTwoForm a g₁ g₂ d c₁ c₂)*((normTwistGram f β)⁻¹).transpose)
  obtain ⟨x₀,y₀,z₀,x₁,y₁,z₁⟩ := norm_twist_actual_raised_three N f β a g₁ g₂ d c₁ c₂ hn eq
  rw [x,y,z,x₀,y₀,z₀,x₁,y₁,z₁]
  refine ⟨by ring,?_,?_⟩ <;> field_simp [hn.ne'] <;> ring

theorem norm_actual_twist_same_Hodge_geometric_transport
    (G F : Tod4.FourMatrix) (J : Tod4.FourMatrix) (sgn : ℝ)
    (hs : sgn=1∨sgn= -1) (hG : G.det<0) (N f β a g₁ g₂ d c₁ c₂ : ℝ)
    (hn : 0<N) (eq : N^2=f+β^2)
    (actualG : normTwistGram f β=J.transpose*G*J)
    (actualF : normTwistTwoForm a g₁ g₂ d c₁ c₂=J.transpose*F*J)
    (oriented : sgn*J.det>0) :
    let B := J.transpose*(Tod4.physicalPointDual G F sgn)*J
    B 0 1=N*d ∧ B 0 2=-(N⁻¹*(β*g₂+f*c₂)) ∧ B 0 3=N⁻¹*(β*g₁+f*c₁) := by
  dsimp only
  have g₀ : (normTwistGram f β).det<0 := by
    rw [norm_twist_actual_frame_determinant,←eq]
    exact neg_lt_zero.mpr (sq_pos_of_pos hn)
  have e := Tod4.physicalPointDual_covariant G (normTwistGram f β) F
    (normTwistTwoForm a g₁ g₂ d c₁ c₂) J 1 sgn (Or.inl rfl) hs hG g₀ actualG actualF
    (by simpa only [one_mul] using oriented)
  rw [←e]
  exact norm_actual_twist_hodge_values N f β a g₁ g₂ d c₁ c₂ hn eq

end
end EMClassification
#print axioms EMClassification.norm_actual_twist_hodge_values
#print axioms EMClassification.norm_actual_twist_same_Hodge_geometric_transport

