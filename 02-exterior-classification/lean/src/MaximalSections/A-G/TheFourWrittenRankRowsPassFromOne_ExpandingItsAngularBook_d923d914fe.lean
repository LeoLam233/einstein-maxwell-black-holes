import C30RTod5TheActualCanonicalAngularCapFieldsInTheSameHeterogeneousBookR6
namespace EMClassification.Tod4
open C30RSeatEnds ContinuousLinearMap
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "Gram" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)

/-- This transport is just the four slot equalities at one physical
point. It deliberately knows nothing about the dependent angular atlas,
the inverse chart, or how the unit section was selected. -/
theorem c30rTod5_four_already_measured_cap_rank_rows_transfer_to_their_exact_installed_coefficient_reads
    (s:ℝ)(u:ℝ×ℝ×ℝ)
    (Γ₀ Γ₁ Γ₂ Γ₃:ℝ)(g₀ g₁ g₂ g₃:Gram)(Y₀ Y₁ Y₂ Y₃ W₀ W₁ W₂ W₃:Ω)
    (old:Γ₀=Γ₁ ∧ g₀=g₁ ∧ Y₀=Y₁ ∧ W₀=W₁)
    (cur:Γ₂=Γ₃ ∧ g₂=g₃ ∧ Y₂=Y₃ ∧ W₂=W₃):
    let L₁:=actualAngularCapCanonicalFactor s (g₁ Y₁ Y₁) u.1 u.2.1 u.2.2
    let L₀:=actualAngularCapCanonicalFactor s (g₀ Y₀ Y₀) u.1 u.2.1 u.2.2
    (Γ₃=L₁*Γ₁ ∧ g₃=L₁ • c30rTod5NativeSharpEndScreen g₁ Y₁ (actualAngularCapJitter s) ∧ Y₃=Y₁ ∧ W₃=W₁) →
    Γ₂=L₀*Γ₀ ∧ g₂=L₀ • c30rTod5NativeSharpEndScreen g₀ Y₀ (actualAngularCapJitter s) ∧ Y₂=Y₀ ∧ W₂=W₀:=by
  intro L₁ L₀ r
  obtain ⟨a,b,c,d⟩:=old
  obtain ⟨A,B,C,D⟩:=cur
  have e:L₀=L₁:=by dsimp only [L₀,L₁]; rw [b,c]
  exact ⟨A.trans (r.1.trans (by rw [e,a])),B.trans (r.2.1.trans (by rw [e,b,c])),
    C.trans (r.2.2.1.trans c.symm),D.trans (r.2.2.2.trans d.symm)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_four_already_measured_cap_rank_rows_transfer_to_their_exact_installed_coefficient_reads
