import C30RTod5TheActualUnnormalizedOuterFlatReferencePaysEveryNativeInverseSpatialSlotAndTheSameLorentzFrame
import C30RTod5EachTemporalPhysicalEndpointPaysItsOwnADMInterpolationInputsR4

namespace EMClassification.Tod4
open Set Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_original_temporal_ADM_read_reconstructs_the_same_matrix_from_only_its_positive_spatial_block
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


/-- The genuinely near-Euclidean spatial block of the original
harmonic end, together with its actual ADM inverse time, already
gives a true four-dimensional Lorentz frame. -/
theorem c30rTod5_the_original_harmonic_matrix_with_small_spatial_residue_has_its_own_true_lorentz_frame
    (G:Matrix Ix4 Ix4 ℝ)(gu:IsUnit G.det)(GS:G.transpose=G)(time:(G⁻¹) 0 0<0)
    (near:∀i j:Ix3,|G i.succ j.succ-(if i=j then 1 else 0)|≤(1/18:ℝ)):
    ∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀u v,actualFillingPair4 G u v=graphMinkowskiPair (J u) (J v):=by
  let h:=actualFillingAdaptedSpatialMetric G
  have hp(u:Ix3→ℝ)(un:u≠0):0<spinPhysicalQuadratic h u:=by
    let B:ℝ:=∑i:Ix3,(u i)^2
    have Bp:0<B:=by
      have e:∃i,u i≠0:=by by_contra! h;exact un (funext h)
      obtain ⟨i,ui⟩:=e
      exact (sq_pos_of_ne_zero ui).trans_le (Finset.single_le_sum (fun j _=>sq_nonneg (u j)) (Finset.mem_univ i))
    let d (i j:Ix3):ℝ:=(G i.succ j.succ-(if i=j then 1 else 0))*u j*u i
    have dir:spinPhysicalQuadratic h u=B+∑i:Ix3,∑j:Ix3,d i j:=by
      unfold spinPhysicalQuadratic
      change (∑i:Ix3,∑j:Ix3,G i.succ j.succ*u i*u j)=_
      have Bs:(∑i:Ix3,∑j:Ix3,(if i=j then (1:ℝ) else 0)*u j*u i)=B:=by
        simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,B,pow_two]
      rw [←Bs,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      unfold d
      ring
    have oneTerm(i j:Ix3):-B/18≤d i j:=by
      have ui:(u i)^2≤B:=Finset.single_le_sum (fun k _=>sq_nonneg (u k)) (Finset.mem_univ i)
      have uj:(u j)^2≤B:=Finset.single_le_sum (fun k _=>sq_nonneg (u k)) (Finset.mem_univ j)
      have bb:|u j| * |u i|≤B:=by
        nlinarith only [ui,uj,sq_nonneg (|u j|-|u i|),sq_abs (u j),sq_abs (u i)]
      have E:|d i j|≤B/18:=by
        rw [show |d i j|=|G i.succ j.succ-(if i=j then 1 else 0)| * (|u j| * |u i|) by
          change |(G i.succ j.succ-(if i=j then 1 else 0))*u j*u i|=_
          rw [abs_mul,abs_mul,mul_assoc]]
        exact (mul_le_mul (near i j) bb (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)).trans_eq (by ring)
      linarith only [(abs_le.mp E).1]
    have sum:-(B/2)≤∑i:Ix3,∑j:Ix3,d i j:=by
      calc
        _=(∑i:Ix3,∑j:Ix3,-B/18):=by simp;ring
        _≤_:=Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>oneTerm i j))
    rw [dir]
    linarith only [sum,Bp]
  obtain ⟨ap,HS,HP,Gexpr⟩:=
    c30rTod5_original_temporal_ADM_read_reconstructs_the_same_matrix_from_only_its_positive_spatial_block G gu GS time hp
  rw [Gexpr]
  exact (c30rTod5_positive_ADM_collar_slots_supply_the_original_tensor_its_exact_Lorentz_frame
    _ _ _ 1 ap HS HP).2.2.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_harmonic_matrix_with_small_spatial_residue_has_its_own_true_lorentz_frame
