import TOD2_NORM_TRUE_UNIT_SHIFT_FRAME_R4
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Real stationary frame parameters cannot degenerate in
the transverse estimates: the same b_z≥1/2 and h_zz≤2 give
a uniform lower bound for β and N, and pay β/N-1 by f. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2850000

theorem norm_original_stationary_beta_uniform_from_spatial_pair
    (h : Matrix (Fin 3) (Fin 3) ℝ) (b Y : Fin 3→ℝ) (β : ℝ)
    (β0 : 0<β) (hs : hᵀ=h)
    (pos : ∀v:Fin 3→ℝ,0≤normOriginalSpatialPair h v v)
    (nY : normOriginalSpatialPair h Y Y=1)
    (zY : ∀v:Fin 3→ℝ,normOriginalSpatialPair h v Y=(b ⬝ᵥ v)/β)
    (B : 1/2≤b (2:Fin 3)) (hzz : h 2 2≤2) :
    (1/4:ℝ)≤β := by
  let U : Fin 3→ℝ := ![0,0,1]
  let a := normOriginalSpatialPair h U Y
  have aR : a=b 2/β := by
    unfold a
    rw [zY]
    congr 1
    simp [U,dotProduct,Fin.sum_univ_succ]
  have hh : normOriginalSpatialPair h U U=h 2 2 := by
    simp [U,normOriginalSpatialPair,dotProduct,Matrix.mulVec,Fin.sum_univ_succ]
  have g (v w:Fin 3→ℝ) (u:ℝ) :
      normOriginalSpatialPair h (fun i=>v i-u*w i) (fun i=>v i-u*w i)=
      normOriginalSpatialPair h v v-u*normOriginalSpatialPair h v w-
        u*normOriginalSpatialPair h w v+u^2*normOriginalSpatialPair h w w := by
    simp [normOriginalSpatialPair,dotProduct,Matrix.mulVec,Fin.sum_univ_succ]
    ring
  have hC := pos (fun i=>U i-a*Y i)
  rw [g,hh,nY,norm_original_spatial_pair_symm h hs Y U] at hC
  change 0≤h 2 2-a*a-a*a+a^2*1 at hC
  have pac : a^2≤2 := by nlinarith only [hC,hzz]
  have a0 : 0<a := by rw [aR];exact div_pos (by linarith only [B]) β0
  have ale : a≤2 := by
    by_contra! no
    nlinarith only [pac,sq_nonneg (a-2),a0,no]
  have ap : a*β=b 2 := by rw [aR,div_mul_cancel₀ _ β0.ne']
  have p := mul_le_mul_of_nonneg_right ale β0.le
  linarith only [B,ap,p]

theorem norm_stationary_actual_normal_positive_gap_prices
    (N β f : ℝ) (N0 : 0<N) (b : 1/4≤β) (f0 : 0<f) (h : N^2=f+β^2) :
    β<N ∧ (1/2:ℝ)≤N+β ∧ |β/N-1|≤8*f ∧ 0<f/(N+β) ∧ f/(N+β)≤2*f := by
  have b0 : 0<β := (by norm_num : (0:ℝ)<1/4).trans_le b
  have nb : β<N := by
    by_contra! P
    have e := mul_nonneg (sub_nonneg.mpr P) (add_pos b0 N0).le
    nlinarith only [e,f0,h]
  have sum : (1/2:ℝ)≤N+β := by linarith only [b,nb]
  have sum0 : 0<N+β := add_pos N0 b0
  have a1 : 0<N*(N+β) := mul_pos N0 sum0
  have a8 : (1/8:ℝ)≤N*(N+β) := by
    have v := mul_le_mul (show (1/4:ℝ)≤N by linarith only [nb,b]) sum (by norm_num) N0.le
    norm_num at v
    exact v
  have e : β/N-1= -(f/(N*(N+β))) := by
    field_simp [N0.ne',sum0.ne']
    nlinarith only [h]
  refine ⟨nb,sum,?_,div_pos f0 sum0,?_⟩
  · rw [e,abs_neg,abs_of_pos (div_pos f0 a1),div_le_iff₀ a1]
    nlinarith only [mul_le_mul_of_nonneg_left a8 f0.le]
  · rw [div_le_iff₀ sum0]
    nlinarith only [mul_le_mul_of_nonneg_left sum f0.le]

end
end EMClassification
#print axioms EMClassification.norm_original_stationary_beta_uniform_from_spatial_pair
#print axioms EMClassification.norm_stationary_actual_normal_positive_gap_prices
