import C30RTod5TheGenuineNearlyFlatHarmonicSpatialGramSuppliesTheActualRawLorentzFrameAndBothExactSwitchEndpointsR3

namespace EMClassification.Tod4
open Set Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- Existing exact ADM spatial shear calculation, used with a genuinely
arbitrary positive three-block rather than with a near-flat harmonic block. -/
private theorem oneSpatialBlockAndTheTemporalCofactor
    (G : Matrix Ix4 Ix4 ℝ) (Gu : IsUnit G.det) (GS : G.transpose=G)
    (clock : (G⁻¹) 0 0<0)
    (hp₀:∀u:Ix3→ℝ,u≠0→0<spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric G) u):
    let a := -((G⁻¹) 0 0)⁻¹
    let h := actualFillingAdaptedSpatialMetric G
    let Z := actualFillingReadOriginalADMShift G
    0<a ∧ h.transpose=h ∧
      (∀ u : Ix3→ℝ,u≠0→0<spinPhysicalQuadratic h u) ∧
      G=actualFillingADMShiftMatrix (c30rTod5ActualTimeSpatialBlock (-a) h) Z 1 := by
  intro a h Z
  have c0 : (G⁻¹) 0 0≠0 := clock.ne
  have ap : 0<a := neg_pos.mpr (inv_lt_zero.mpr clock)
  have hS : h.transpose=h := by
    ext i j
    exact congrArg (fun K : R4=>K i.succ j.succ) GS
  have hp:∀u:Ix3→ℝ,u≠0→0<spinPhysicalQuadratic h u:=hp₀
  let D := actualFillingADMShiftMatrix G Z (-1)
  have Dm := actualFilling_shift_same_true_density_and_inverse_time_slot G Z (-1) Gu
  have Du : IsUnit D.det := Dm.1.symm ▸ Gu
  have DS : D.transpose=D := by
    unfold D actualFillingADMShiftMatrix actualRankMetric
    simp only [one_smul,Matrix.transpose_mul,Matrix.transpose_transpose,GS,Matrix.mul_assoc]
  have inv₀ : (D⁻¹) 0 0=(G⁻¹) 0 0 := by
    simpa only [actualFillingADMSpatialShift,Fin.cases_zero,zero_mul,mul_zero,add_zero,sub_zero] using Dm.2 0 0
  have invi (i : Ix3) : (D⁻¹) i.succ 0=0 := by
    rw [Dm.2]
    simp only [actualFillingADMSpatialShift,Fin.cases_zero,Fin.cases_succ,zero_mul,mul_zero,add_zero,sub_zero]
    change (G⁻¹) i.succ 0-(-1)*((-((G⁻¹) i.succ 0)/(G⁻¹) 0 0)*((G⁻¹) 0 0))=0
    field_simp [c0] <;> ring
  have Dcol (i : Ix4) : D i 0*(G⁻¹) 0 0=(1:Matrix Ix4 Ix4 ℝ) i 0 := by
    have eq := congrArg (fun K : R4=>K i 0) (Matrix.mul_nonsing_inv D Du)
    change (∑ j : Ix4,D i j*(D⁻¹) j 0)=(1:Matrix Ix4 Ix4 ℝ) i 0 at eq
    rw [Fin.sum_univ_succ,inv₀] at eq
    simpa only [invi,mul_zero,Finset.sum_const_zero,add_zero] using eq
  have D00 : D 0 0= -a := by
    have P : D 0 0*(G⁻¹) 0 0=1 := by simpa only [Matrix.one_apply,ite_true] using Dcol 0
    change D 0 0=-(-((G⁻¹) 0 0)⁻¹)
    rw [neg_neg,inv_eq_one_div]
    exact (eq_div_iff c0).mpr P
  have Di (i : Ix3) : D i.succ 0=0 := by
    have P := Dcol i.succ
    rw [Matrix.one_apply,if_neg (Fin.succ_ne_zero i)] at P
    exact (mul_eq_zero.mp P).resolve_right c0
  have Dj (i : Ix3) : D 0 i.succ=0 :=
    (congrArg (fun K : R4=>K i.succ 0) DS).trans (Di i)
  let W := actualFillingADMShear Z (-1)
  have Dpair : D=W.transpose*G*W := by
    unfold D W actualFillingADMShear actualFillingADMShiftMatrix actualRankMetric
    simp only [one_smul]
  have Wij (i : Ix4) (j : Ix3) : W i j.succ=if i=j.succ then 1 else 0 := by
    simp only [W,actualFillingADMShear,actualRankA,Matrix.add_apply,rankTerm_slot,
      actualFillingADMTimeCovector,Fin.cases_succ,zero_div,mul_zero,add_zero,Matrix.one_apply]
  have DSpa (i j : Ix3) : D i.succ j.succ=h i j := by
    have left (k : Ix4) : (W.transpose*G) i.succ k=G i.succ k := by
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply,Wij,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [Dpair,Matrix.mul_apply]
    simp only [left,Wij,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] <;> rfl
  have diag : D=c30rTod5ActualTimeSpatialBlock (-a) h := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact D00
    · exact Dj _
    · exact Di _
    · exact DSpa _ _
  refine ⟨ap,hS,hp,?_⟩
  rw [←diag]
  change G=actualFillingADMShiftMatrix (actualFillingADMShiftMatrix G Z (-1)) Z 1
  rw [actualFilling_true_original_ADM_shear_changes_only_the_same_shift_parameter,neg_add_cancel]
  have z : rankTerm (fun _ : Ix4=>(0:ℝ)) actualFillingADMTimeCovector=0 := by
    ext i j
    simp only [rankTerm_slot,zero_mul,Matrix.zero_apply]
  simp only [actualFillingADMShiftMatrix,actualRankMetric,actualRankA,zero_mul,one_smul,div_one,z,
    add_zero,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]




theorem c30rTod6_a_true_symmetric_four_gram_with_positive_spatial_block_and_negative_determinant_owns_its_exact_negative_inverse_time_and_complete_Lorentz_coframe
 (G:Matrix Ix4 Ix4 ℝ)(gs:G.transpose=G)(neg:G.det<0)
 (pos:∀u:Ix3→ℝ,u≠0→0<spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric G) u):
 (G⁻¹) 0 0<0 ∧
 ∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀u v,actualFillingPair4 G u v=graphMinkowskiPair (J u) (J v):=by
 classical
 let h:=actualFillingAdaptedSpatialMetric G
 have sym:h.transpose=h:=by ext i j;exact congrArg (fun x:Matrix Ix4 Ix4 ℝ=>x i.succ j.succ) gs
 have herm:h.IsHermitian:=by simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using sym
 have pd:h.PosDef:=by
   apply Matrix.PosDef.of_dotProduct_mulVec_pos herm
   intro x hx
   have q:=pos x hx
   change 0<∑i:Ix3,∑j:Ix3,h i j*x i*x j at q
   simp only [Pi.star_apply,star_trivial,dotProduct,Matrix.mulVec,Finset.mul_sum]
   convert q using 1
   apply Finset.sum_congr rfl
   intro i _
   apply Finset.sum_congr rfl
   intro j _
   ring
 have minor:G.adjugate 0 0=h.det:=by
   rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
   simp only [Fin.val_zero,Nat.add_zero,pow_zero,one_mul]
   apply congrArg Matrix.det
   ext i j
   change G ((0:Ix4).succAbove i) ((0:Ix4).succAbove j)= G i.succ j.succ
   simp only [Fin.succAbove_zero]
 have slot:G⁻¹ 0 0=G.det⁻¹*h.det:=by
   change (Ring.inverse G.det) • G.adjugate 0 0=_
   rw [Ring.inverse_eq_inv, minor]
   rfl
 have clock:(G⁻¹) 0 0<0:=by rw [slot];exact mul_neg_of_neg_of_pos (inv_lt_zero.mpr neg) pd.det_pos
 obtain ⟨ap,hs,hp,components⟩:=oneSpatialBlockAndTheTemporalCofactor G (isUnit_iff_ne_zero.mpr neg.ne) gs clock pos
 refine ⟨clock,?_⟩
 rw [components]
 exact (c30rTod5_positive_ADM_collar_slots_supply_the_original_tensor_its_exact_Lorentz_frame _ _ _ 1 ap hs hp).2.2.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_a_true_symmetric_four_gram_with_positive_spatial_block_and_negative_determinant_owns_its_exact_negative_inverse_time_and_complete_Lorentz_coframe
