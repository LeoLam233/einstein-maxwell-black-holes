import TOD2_NORM_TWIST_FRAME_BLOCK_R4
import Mathlib.Tactic.FinCases

/-! Congruence of the stationary metric block under the real
frame (time generator, unit shift, Gram pair), keeping the
off-diagonal entries from b. -/
namespace EMClassification
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 4500

def normOriginalStationaryMetricBlock (f : ℝ) (b : Fin 3→ℝ)
    (h : Matrix (Fin 3) (Fin 3) ℝ) : Tod4.FourMatrix :=
  Fin.cases (Fin.cases (-f) b) (fun i=>Fin.cases (b i) (h i))

def normOriginalStationaryFrameColumns (Y e₀ e₁ : Fin 3→ℝ) : Tod4.FourMatrix :=
  Fin.cases (![1,0,0,0] : Fin 4→ℝ) (fun i=>![0,Y i,e₀ i,e₁ i])

def normStationaryMatrixPair (G : Tod4.FourMatrix) (u v : Fin 4→ℝ) :=
  u ⬝ᵥ (G *ᵥ v)

private theorem norm_stationary_covariant_congruence_entry (G J : Tod4.FourMatrix)
    (i j : Fin 4) :
    (Jᵀ*G*J) i j=normStationaryMatrixPair G (fun a=>J a i) (fun a=>J a j) := by
  simp only [normStationaryMatrixPair,Matrix.mul_apply,Matrix.transpose_apply,
    dotProduct,Matrix.mulVec]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem norm_stationary_matrix_pair_four_cases
    (f : ℝ) (b u v : Fin 3→ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    let G := normOriginalStationaryMetricBlock f b h
    let T : Fin 4→ℝ := Fin.cases 1 0
    let U : Fin 4→ℝ := Fin.cases 0 u
    let V : Fin 4→ℝ := Fin.cases 0 v
    normStationaryMatrixPair G T T= -f ∧
    normStationaryMatrixPair G T V=b ⬝ᵥ v ∧
    normStationaryMatrixPair G U T=b ⬝ᵥ u ∧
    normStationaryMatrixPair G U V=u ⬝ᵥ (h *ᵥ v) := by
  dsimp only
  simp only [normStationaryMatrixPair, normOriginalStationaryMetricBlock,
    Matrix.mulVec, dotProduct,Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
    Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
    one_mul, mul_one, add_zero,zero_add,true_and]
  refine ⟨?_,trivial⟩
  simp only [mul_comm (u _)]

theorem norm_actual_stationary_frame_congruence
    (f β : ℝ) (b Y : Fin 3→ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (e : Fin 2→Fin 3→ℝ)
    (hY : Y ⬝ᵥ (h *ᵥ Y)=1) (hTY : b ⬝ᵥ Y=β)
    (hTrans : ∀i:Fin 2,b ⬝ᵥ e i=0 ∧ Y ⬝ᵥ (h *ᵥ e i)=0 ∧ e i ⬝ᵥ (h *ᵥ Y)=0)
    (hOrth : ∀i j:Fin 2,e i ⬝ᵥ (h *ᵥ e j)=(1:Matrix (Fin 2) (Fin 2) ℝ) i j) :
    let J := normOriginalStationaryFrameColumns Y (e 0) (e 1)
    normTwistGram f β=Jᵀ*normOriginalStationaryMetricBlock f b h*J := by
  intro J
  have c0 : (fun a=>J a 0)=Fin.cases (1:ℝ) (0:Fin 3→ℝ) := by
    funext i
    refine Fin.cases rfl (fun _=>rfl) i
  have c1 : (fun a=>J a 1)=Fin.cases (0:ℝ) Y := by
    funext i
    refine Fin.cases rfl (fun _=>rfl) i
  have c2 : (fun a=>J a 2)=Fin.cases (0:ℝ) (e 0) := by
    funext i
    refine Fin.cases rfl (fun _=>rfl) i
  have c3 : (fun a=>J a 3)=Fin.cases (0:ℝ) (e 1) := by
    funext i
    refine Fin.cases rfl (fun _=>rfl) i
  let G := normOriginalStationaryMetricBlock f b h
  have A : normStationaryMatrixPair G (Fin.cases 1 0) (Fin.cases 1 0)= -f :=
    (norm_stationary_matrix_pair_four_cases f b Y Y h).1
  have B (v:Fin 3→ℝ) : normStationaryMatrixPair G (Fin.cases 1 0) (Fin.cases 0 v)=b ⬝ᵥ v :=
    (norm_stationary_matrix_pair_four_cases f b Y v h).2.1
  have C (v:Fin 3→ℝ) : normStationaryMatrixPair G (Fin.cases 0 v) (Fin.cases 1 0)=b ⬝ᵥ v :=
    (norm_stationary_matrix_pair_four_cases f b v Y h).2.2.1
  have D (u v:Fin 3→ℝ) : normStationaryMatrixPair G (Fin.cases 0 u) (Fin.cases 0 v)=
      u ⬝ᵥ (h *ᵥ v) := (norm_stationary_matrix_pair_four_cases f b u v h).2.2.2
  have h0 := hTrans 0
  have h1 := hTrans 1
  change normTwistGram f β=Jᵀ*G*J
  ext i j
  rw [norm_stationary_covariant_congruence_entry]
  have all4 (k:Fin 4) : k=0∨k=1∨k=2∨k=3 := by fin_cases k <;> decide
  rcases all4 i with rfl|rfl|rfl|rfl <;> rcases all4 j with rfl|rfl|rfl|rfl <;>
    simp [c0,c1,c2,c3,A,B,C,D,hTY,hY,h0.1,h0.2.1,h0.2.2,h1.1,h1.2.1,h1.2.2,hOrth,
      normTwistGram]

end
end EMClassification
#print axioms EMClassification.norm_stationary_matrix_pair_four_cases
#print axioms EMClassification.norm_actual_stationary_frame_congruence
