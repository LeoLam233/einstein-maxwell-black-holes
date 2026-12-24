import C30RTod5TheTrueInstalledCartesianOuterTensorClosenessPaysAllUniformAdmissibleOldHeightChordMarginsR3
import C30RTod5TheTrueMarkedOuterAnnulusHasItsOriginalClockTimelikeThroughoutTheActualFlatCutoffR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-- The original unrenormalized clock keeps its lapse a.  The three
actual harmonic spatial legs are Euclidean, and the time inverse
column has no improper rescaling to unit lapse. -/
theorem c30rTod5_the_outer_original_flat_reference_has_its_exact_inverse_spatial_slots_and_native_lorentz_structure
    (a:ℝ)(ap:0<a):
    let M:=c30rTod5ActualTimeSpatialBlock (-a^2) (1:Matrix Ix3 Ix3 ℝ)
    M.det<0 ∧ M.transpose=M ∧ (M⁻¹) 0 0= -1/a^2 ∧
      (∀i j:Ix3,(M⁻¹) i.succ j.succ=if i=j then 1 else 0) ∧
      (∀i:Ix3,(M⁻¹) i.succ 0=0) ∧
      ∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀u v,actualFillingPair4 M u v=graphMinkowskiPair (L u) (L v):=by
  intro M
  have sq:0<a^2:=sq_pos_of_pos ap
  have idp(v:Ix3→ℝ)(V:v≠0):0<spinPhysicalQuadratic (1:Matrix Ix3 Ix3 ℝ) v:=by
    classical
    have hn:∃i,v i≠0:=by by_contra! h;exact V (funext h)
    obtain ⟨i,I⟩:=hn
    have val:spinPhysicalQuadratic (1:Matrix Ix3 Ix3 ℝ) v=∑k:Ix3,v k^2:=by
      unfold spinPhysicalQuadratic
      apply Finset.sum_congr rfl
      intro k _
      simp [Matrix.one_apply,pow_two,ite_mul,mul_ite]
    rw [val]
    exact (sq_pos_of_ne_zero I).trans_le (Finset.single_le_sum (fun k _=>sq_nonneg (v k)) (Finset.mem_univ i))
  have g₀:=c30rTod5_positive_ADM_collar_slots_supply_the_original_tensor_its_exact_Lorentz_frame
    (a^2) (1:Matrix Ix3 Ix3 ℝ) 0 0 sq Matrix.transpose_one idp
  have z:rankTerm (fun _ : Ix4=>(0:ℝ)) actualFillingADMTimeCovector=0:=by
    ext i j
    simp [rankTerm_slot]
  have N:actualFillingADMShiftMatrix M 0 0=M:=by
    simp only [actualFillingADMShiftMatrix,actualRankMetric,actualRankA,zero_mul,one_smul,div_one,z,
      add_zero,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
  change (actualFillingADMShiftMatrix M 0 0).det<0 ∧
    (actualFillingADMShiftMatrix M 0 0).transpose=actualFillingADMShiftMatrix M 0 0 ∧
    ((actualFillingADMShiftMatrix M 0 0)⁻¹) 0 0= -1/a^2 ∧ _ at g₀
  rw [N] at g₀
  let b:Ix4→ℝ:=Fin.cases (-a^2) (fun _=>1)
  have f:M=Matrix.diagonal b:=by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [M,b,c30rTod5ActualTimeSpatialBlock,Matrix.diagonal_apply,Matrix.one_apply,(Fin.succ_ne_zero _).symm,Fin.succ_ne_zero]
  let U:Matrix Ix4 Ix4 ℝ:=Matrix.diagonal (fun i=>(b i)⁻¹)
  have u₁:M*U=1:=by
    rw [f,show U=Matrix.diagonal (fun i=>(b i)⁻¹) from rfl,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hj:i=j
    · subst j
      rw [Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
      apply mul_inv_cancel₀
      cases i using Fin.cases <;> simp [b,sq.ne']
    · simp [Matrix.diagonal_apply,Matrix.one_apply,hj]
  have uid:M⁻¹=U:=by
    calc
      _=M⁻¹*(M*U):=by rw [u₁,Matrix.mul_one]
      _=(M⁻¹*M)*U:=(Matrix.mul_assoc _ _ _).symm
      _=U:=by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr g₀.1.ne),Matrix.one_mul]
  refine ⟨g₀.1,g₀.2.1,g₀.2.2.1,?_,?_,g₀.2.2.2⟩
  · intro i j
    rw [uid]
    simp [U,b,Matrix.diagonal_apply]
  · intro i
    rw [uid]
    simp [U,Matrix.diagonal_apply,Fin.succ_ne_zero]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_outer_original_flat_reference_has_its_exact_inverse_spatial_slots_and_native_lorentz_structure
