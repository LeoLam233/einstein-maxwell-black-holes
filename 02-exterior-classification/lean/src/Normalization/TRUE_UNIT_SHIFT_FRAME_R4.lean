import TOD2_NORM_PHYSICAL_TRANSVERSE_FRAME_GRAM_R4
import TOD2_NORM_PHYSICAL_TRANSVERSE_ORIENTATION_R2
import Mathlib.Tactic.FinCases

/-! In the actual C30R transverse frame, first construct the
unit shift direction from the same spatial metric and covector.
Its scalar products are not extra assumptions of the Gram calculation. -/
namespace EMClassification
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2300000

abbrev ShiftIx := Fin 3

def normOriginalSpatialPair (h : Matrix ShiftIx ShiftIx ℝ) (u v : ShiftIx→ℝ) : ℝ :=
  u ⬝ᵥ (h *ᵥ v)

theorem norm_original_spatial_pair_symm
    (h : Matrix ShiftIx ShiftIx ℝ) (hs : hᵀ=h) (u v : ShiftIx→ℝ) :
    normOriginalSpatialPair h u v=normOriginalSpatialPair h v u := by
  change (∑i:ShiftIx,u i*(∑j:ShiftIx,h i j*v j))=∑i:ShiftIx,v i*(∑j:ShiftIx,h i j*u j)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have p : h i j=h j i := (congrFun (congrFun hs i) j).symm
  rw [p]
  ring

theorem norm_original_spatial_pair_scale
    (h : Matrix ShiftIx ShiftIx ℝ) (u v : ShiftIx→ℝ) (a : ℝ) :
    normOriginalSpatialPair h u (fun i=>a*v i)=a*normOriginalSpatialPair h u v := by
  change (∑i:ShiftIx,u i*(∑j:ShiftIx,h i j*(a*v j)))=a*(∑i:ShiftIx,u i*(∑j:ShiftIx,h i j*v j))
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem norm_original_spatial_dual_causal_pair
    (h : Matrix ShiftIx ShiftIx ℝ) (_hs : hᵀ=h) (b bdual : ShiftIx→ℝ)
    (reads : h *ᵥ bdual=b)
    (positive : ∀v:ShiftIx→ℝ,v≠0→0<normOriginalSpatialPair h v v)
    (nonzero : b (2:ShiftIx)≠0) :
    let β := Real.sqrt (b ⬝ᵥ bdual)
    let Y := fun i=>β⁻¹*bdual i
    0<β ∧ b ⬝ᵥ Y=β ∧ normOriginalSpatialPair h Y Y=1 ∧
      (∀v:ShiftIx→ℝ,normOriginalSpatialPair h v Y=(b ⬝ᵥ v)/β) := by
  intro β Y
  have vd : bdual≠0 := by
    intro h0
    rw [h0] at reads
    have k := congrFun reads (2:ShiftIx)
    apply nonzero
    simpa using k.symm
  have hf : 0<b ⬝ᵥ bdual := by
    have v := positive bdual vd
    unfold normOriginalSpatialPair at v
    rw [reads,dotProduct_comm] at v
    exact v
  have β0 : 0<β := Real.sqrt_pos.2 hf
  have β2 : β^2=b ⬝ᵥ bdual := Real.sq_sqrt hf.le
  have scale : ∀v:ShiftIx→ℝ,normOriginalSpatialPair h v Y=(b ⬝ᵥ v)/β := by
    intro v
    change normOriginalSpatialPair h v (fun i=>β⁻¹*bdual i)=_
    rw [norm_original_spatial_pair_scale]
    unfold normOriginalSpatialPair
    rw [reads,dotProduct_comm,div_eq_mul_inv,mul_comm]
  have m : b ⬝ᵥ Y=β := by
    change (∑i:ShiftIx,b i*(β⁻¹*bdual i))=β
    simp_rw [show ∀i:ShiftIx,b i*(β⁻¹*bdual i)=β⁻¹*(b i*bdual i) by intro i;ring,←Finset.mul_sum]
    change β⁻¹*(b ⬝ᵥ bdual)=β
    rw [←β2]
    field_simp [β0.ne']
  refine ⟨β0,m,?_,scale⟩
  rw [scale,m,div_self β0.ne']

theorem norm_original_actual_shift_and_transverse_are_orthogonal
    (h : Matrix ShiftIx ShiftIx ℝ) (hs : hᵀ=h) (b bdual : ShiftIx→ℝ)
    (reads : h *ᵥ bdual=b)
    (positive : ∀v:ShiftIx→ℝ,v≠0→0<normOriginalSpatialPair h v v)
    (nonzero : b (2:ShiftIx)≠0)
    (r s t : ℝ) (hr : 0<r) (ht : 0<t) (hD : 0<r*t-s^2)
    (actual : normTransverseActualSpatialGram h b=normTransverseGram r s t) :
    let β := Real.sqrt (b ⬝ᵥ bdual)
    let Y := fun i=>β⁻¹*bdual i
    let e := normTransverseActualOrthoBasis b (normTransverseGramInverseRoot r s t)
    0<β ∧ b ⬝ᵥ Y=β ∧ normOriginalSpatialPair h Y Y=1 ∧
      (∀i:Fin 2,b ⬝ᵥ e i=0 ∧ normOriginalSpatialPair h Y (e i)=0 ∧
        normOriginalSpatialPair h (e i) Y=0) ∧
      (∀i j:Fin 2,normOriginalSpatialPair h (e i) (e j)=(1:TransverseMatrix) i j) := by
  intro β Y e
  obtain ⟨p,q,w,H⟩ := norm_original_spatial_dual_causal_pair h hs b bdual reads positive nonzero
  refine ⟨p,q,w,?_,norm_transverse_true_Gram_orthonormalization h b r s t hr ht hD actual⟩
  intro i
  have e0 : b ⬝ᵥ e i=0 := norm_transverse_true_orthobasis_retains_shift_kernel b _ nonzero i
  refine ⟨e0,?_,?_⟩
  · rw [norm_original_spatial_pair_symm h hs,H,e0,zero_div]
  · rw [H,e0,zero_div]

end
end EMClassification
#print axioms EMClassification.norm_original_spatial_dual_causal_pair
#print axioms EMClassification.norm_original_actual_shift_and_transverse_are_orthogonal
