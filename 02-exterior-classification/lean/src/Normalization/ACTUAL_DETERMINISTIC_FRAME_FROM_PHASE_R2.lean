import TOD2_NORM_ACTUAL_EXPLICIT_SPATIAL_SHIFT_DUAL_R2
import TOD2_NORM_TRUE_STATIONARY_COEFFICIENTS_SMOOTH_R4
import TOD2_NORM_ACTUAL_STATIONARY_FRAME_ORIENTATION
import TOD2_NORM_ACTUAL_SHIFT_UNIFORM_POSITIVE_CORE_R2
import TOD2_NORM_TRANSVERSE_GRAM_ROOT_CLOSENESS_R5
import TOD2_NORM_ACTUAL_FRAME_NORMAL_AND_HELICITY_R2

/-! One real frame is produced from the actual values of
f>0,h,b at a sufficiently far point, with the same β,N in
the twist and helicity identities, and explicit positivity. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4650
set_option maxHeartbeats 3900000

theorem norm_actual_fixed_stationary_frame_from_same_phase
    (f ε : ℝ) (b : Fin 3→ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ)
    (f0 : 0<f) (e0 : 0≤ε) (e1 : ε≤1/48)
    (hSym : hᵀ=h) (B : (1/2:ℝ)≤b 2)
    (hh : ∀i j:Fin 3,|h i j-(if i=j then (1:ℝ) else 0)|≤ε)
    (hq : ∀i:Fin 2,|b i.castSucc/b (2:Fin 3)|≤ε) :
    let β := normActualFixedSpatialShiftLength h b
    let Y := normActualFixedSpatialUnitShift h b
    let N := normActualFixedSpatialLapse f h b
    let r := (normActualStationaryGramCoordinates h b).1
    let s := (normActualStationaryGramCoordinates h b).2.1
    let t := (normActualStationaryGramCoordinates h b).2.2
    0<r ∧ 0<t ∧ 0<r*t-s^2 ∧ 1/4≤β ∧ 0<β ∧ 0<N ∧ N^2=f+β^2 ∧
      let M := normTransverseGramInverseRoot r s t
      let V := normTransverseGramRoot r s t
      let e := normTransverseActualOrthoBasis b M
      let J := normOriginalStationaryFrameColumns Y (e 0) (e 1)
      let G := normOriginalStationaryMetricBlock f b h
      normTransverseActualSpatialGram h b=normTransverseGram r s t ∧
      0<J.det ∧ normTwistGram f β=Jᵀ*G*J ∧
      (∀i j:Fin 2,|M i j-(1:TransverseMatrix) i j|≤180*ε) ∧
      V*M=1 ∧ M*V=1 ∧ 1/2≤N+β ∧ |β/N-1|≤8*f ∧
      (∀u:Fin 3→ℝ,normOriginalSpatialPair h u Y=(b ⬝ᵥ u)/β) := by
  have hsmall (i j:Fin 3) : |h i j-(if i=j then (1:ℝ) else 0)|≤1/12 :=
    (hh i j).trans (by linarith only [e1])
  have bZ : 0<b (2:Fin 3) := (by norm_num : (0:ℝ)<1/2).trans_le B
  let bd := normActualFixedSpatialShiftDual h b
  have dual : h *ᵥ bd=b := norm_actual_fixed_spatial_shift_dual_reads h b hsmall
  have priced (u:Fin 3→ℝ) : (3/4:ℝ)*(∑i:Fin 3,u i^2)≤normOriginalSpatialPair h u u :=
    norm_actual_spatial_quadratic_positive_near_identity h hsmall u
  have nonneg (u:Fin 3→ℝ) : 0≤normOriginalSpatialPair h u u :=
    (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _=>sq_nonneg _))).trans (priced u)
  have positive (u:Fin 3→ℝ) (un:u≠0) : 0<normOriginalSpatialPair h u u := by
    have nz : ∃i:Fin 3,u i≠0 := by
      by_contra! r
      exact un (funext r)
    obtain ⟨i,H⟩ := nz
    have c : 0<∑i:Fin 3,u i^2 := (sq_pos_of_ne_zero H).trans_le
      (Finset.single_le_sum (fun j _=>sq_nonneg (u j)) (Finset.mem_univ i))
    exact (mul_pos (by norm_num : (0:ℝ)<3/4) c).trans_le (priced u)
  let β := Real.sqrt (b ⬝ᵥ bd)
  let Y : Fin 3→ℝ := fun i=>β⁻¹*bd i
  obtain ⟨β0,bY,YY,zY⟩ := norm_original_spatial_dual_causal_pair h hSym b bd dual positive bZ.ne'
  have hzz : h 2 2≤2 := by
    have h0 := hh (2:Fin 3) 2
    simp at h0
    linarith only [(abs_le.mp h0).2,e1]
  have beta : (1/4:ℝ)≤β :=
    norm_original_stationary_beta_uniform_from_spatial_pair h b Y β β0 hSym nonneg YY zY B hzz
  let N := Real.sqrt (f+β^2)
  have fβ : 0<f+β^2 := add_pos_of_pos_of_nonneg f0 (sq_nonneg _)
  have N0 : 0<N := Real.sqrt_pos.mpr fβ
  have N2 : N^2=f+β^2 := Real.sq_sqrt fβ.le
  let C := normTransverseActualSpatialGram h b
  let r := C 0 0
  let s := C 0 1
  let t := C 1 1
  have Csym (i j:Fin 2) : C i j=C j i :=
    norm_original_spatial_pair_symm h hSym _ _
  have grams : C=normTransverseGram r s t := by
    ext i j
    have hv : C 1 0=C 0 1 := Csym 1 0
    fin_cases i <;> fin_cases j <;> first | rfl | exact hv
  have Cr : ∀i j:Fin 2,|C i j-(if i=j then (1:ℝ) else 0)|≤5*ε :=
    norm_actual_transverse_Gram_price_from_same_b_h h b ε e0 (e1.trans (by norm_num)) hh hq
  have Cr₀ : |r-1|≤5*ε := by simpa only [r,ite_true,eq_self] using Cr 0 0
  have Cs₀ : |s|≤5*ε := by simpa only [s,show (0:Fin 2)≠1 by decide,ite_false,sub_zero] using Cr 0 1
  have Ct₀ : |t-1|≤5*ε := by simpa only [t,ite_true,eq_self] using Cr 1 1
  obtain ⟨rp,tp,det,mc⟩ := norm_transverse_gram_inverse_root_uniform_close r s t (5*ε)
    (mul_nonneg (by norm_num) e0) (by linarith only [e1]) Cr₀ Cs₀ Ct₀
  have H := norm_original_actual_shift_and_transverse_are_orthogonal h hSym b bd dual positive bZ.ne'
    r s t rp tp det grams
  let M := normTransverseGramInverseRoot r s t
  let root := norm_transverse_gram_root_actual_inverse r s t rp tp det
  let e := normTransverseActualOrthoBasis b M
  have Jdet := norm_actual_stationary_frame_positive_orientation b Y r s t β rp tp det bZ β0 bY
  have G := norm_actual_stationary_frame_congruence f β b Y h e YY bY H.2.2.2.1 H.2.2.2.2
  obtain ⟨_,S,price,_⟩ := norm_stationary_actual_normal_positive_gap_prices N β f N0 beta f0 N2
  exact ⟨rp,tp,det,beta,β0,N0,N2,grams,Jdet,G,fun i j=>(mc i j).trans_eq (by ring),
    root.2.2.1,root.2.1,S,price,zY⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_fixed_stationary_frame_from_same_phase
