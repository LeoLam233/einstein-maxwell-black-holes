import TOD2_NORM_ACTUAL_SAME_PLANAR_TWIST_FROM_RAW_R4
import TOD2_NORM_ACTUAL_PLANAR_C_MULTIPLIER_COEFFICIENTS_R3

/-! The exact scalar square in the multiplier is read
from the same actual C, normalized by the physical
positive Gram root. No separate coefficient is chosen. -/
namespace EMClassification
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4470
set_option maxHeartbeats 3800000

theorem norm_actual_stationary_C_same_scalar_square
    (f ε:ℝ) (b:Ix3→ℝ) (h:Matrix Ix3 Ix3 ℝ)
    (f0:0<f) (e0:0≤ε) (e1:ε≤1/48)
    (hs:hᵀ=h) (B:1/2≤b 2)
    (hh:∀i j:Ix3,|h i j-(if i=j then 1 else 0)|≤ε)
    (hq:∀i:Fin 2,|b i.castSucc/b (2:Ix3)|≤ε) :
    let C := normActualStationaryCAt f b h
    let N := normActualFixedSpatialLapse f h b
    let β := normActualFixedSpatialShiftLength h b
    ((-((C*C) 0 0)=(β/N)^2) ∧ C*C=(-(-((C*C) 0 0))) • (1:TransverseMatrix)) := by
  intro C N β
  obtain ⟨r,t,det,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ :=
    norm_actual_fixed_stationary_frame_from_same_phase f ε b h f0 e0 e1 hs B hh hq
  let p := normActualStationaryGramCoordinates h b
  have sq : C*C= -((β/N)^2) • (1:TransverseMatrix) :=
    norm_actual_planar_twist_selected_Gram_square β N p.1 p.2.1 p.2.2 r t det
  have eq := congrArg (fun C:TransverseMatrix=>C 0 0) sq
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,ite_true,mul_one] at eq
  have val : -((C*C) 0 0)=(β/N)^2 := by rw [eq,neg_neg]
  exact ⟨val,by rw [val];exact sq⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_stationary_C_same_scalar_square
