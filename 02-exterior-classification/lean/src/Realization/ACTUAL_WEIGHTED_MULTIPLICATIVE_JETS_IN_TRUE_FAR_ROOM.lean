import Mathlib.Analysis.Calculus.ContDiff.Bounds
import INPUT_FOUNDATION

/-! Two true weighted coefficient budgets multiply at their native
derivative orders in the same open far room. -/
namespace EMClassification.ConverseGlue
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1530000

theorem original_actual_far_multiply_all_jets_adds_their_weights
    (R:ℝ) (R₀:0≤R) (a b:ℕ) (f g:SpaceModel→ℝ)
    (F:ContDiffOn ℝ ∞ f {x|R<‖x‖}) (G:ContDiffOn ℝ ∞ g {x|R<‖x‖})
    (Bf:∀i:ℕ,∃C>0,∀x:SpaceModel,R<‖x‖→‖iteratedFDeriv ℝ i f x‖≤C/‖x‖^(i+a))
    (Bg:∀i:ℕ,∃C>0,∀x:SpaceModel,R<‖x‖→‖iteratedFDeriv ℝ i g x‖≤C/‖x‖^(i+b)) (n:ℕ) :
    ∃C>0,∀x:SpaceModel,R<‖x‖→‖iteratedFDeriv ℝ n (fun y=>f y*g y) x‖≤C/‖x‖^(n+a+b) := by
  choose d d0 Dh using Bf
  choose e e0 Eh using Bg
  let U:Set SpaceModel:={x|R<‖x‖}
  have Uo : IsOpen U:=isOpen_lt continuous_const continuous_norm
  let W:=∑i∈Finset.range (n+1),(n.choose i:ℝ)*d i*e (n-i)
  have W0 : 0≤W:=Finset.sum_nonneg (fun i _=>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (d0 i).le) (e0 (n-i)).le)
  refine ⟨W+1,by linarith only [W0],fun x X=>?_⟩
  have X0 : 0<‖x‖:=R₀.trans_lt X
  have XU : x∈U:=X
  have FS := F.contDiffAt (Uo.mem_nhds XU)
  have GS := G.contDiffAt (Uo.mem_nhds XU)
  have Fd (i:ℕ) : iteratedFDerivWithin ℝ i f U x=iteratedFDeriv ℝ i f x:=
    iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn (FS.of_le (by simp)) XU
  have Gd (i:ℕ) : iteratedFDerivWithin ℝ i g U x=iteratedFDeriv ℝ i g x:=
    iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn (GS.of_le (by simp)) XU
  have M : iteratedFDerivWithin ℝ n (fun y=>f y*g y) U x=iteratedFDeriv ℝ n (fun y=>f y*g y) x:=
    iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn ((FS.mul GS).of_le (by simp)) XU
  have B := norm_iteratedFDerivWithin_mul_le F G Uo.uniqueDiffOn XU
    (show (n:ℕ∞ω)≤∞ by simp)
  rw [M] at B
  refine B.trans ?_
  calc
    _≤∑i∈Finset.range (n+1),((n.choose i:ℝ)*d i*e (n-i))/‖x‖^(n+a+b) := by
      apply Finset.sum_le_sum
      intro i I
      rw [Fd i,Gd (n-i)]
      have iN : i≤n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp I)
      have K : (i+a)+((n-i)+b)=n+a+b:=by omega
      calc
        _≤((n.choose i:ℝ)*(d i/‖x‖^(i+a)))*(e (n-i)/‖x‖^((n-i)+b)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Dh i x X) (Nat.cast_nonneg _)) (Eh (n-i) x X) (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (d0 i).le (pow_nonneg X0.le _)))
        _=((n.choose i:ℝ)*d i*e (n-i))/‖x‖^(n+a+b) := by
          rw [←K,pow_add]
          ring
    _=W/‖x‖^(n+a+b):=by rw [Finset.sum_div]
    _≤(W+1)/‖x‖^(n+a+b):=div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg X0.le _)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_far_multiply_all_jets_adds_their_weights
