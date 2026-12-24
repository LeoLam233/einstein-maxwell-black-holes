import integration_tod3.RestActualFoliationNormalAcceleration
import NULL_AREA_ACTUAL_WEIGHTED_DIVERGENCE_R3

/-! In coordinates adapted to the true original maximal graph,
the lower spatial block is its induced metric. Its determinant
and the genuine lapse give the actual spacetime volume density.
No spatial shift enters this factor. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

def restMassPhysicalSpatialBlock (G : Cov2) (x : SpaceTimeModel) : Matrix Ix3 Ix3 ℝ :=
  Matrix.of (fun i j=>G x i.succ j.succ)

theorem rest_mass_ADM_spatial_minor_reads_same_matrix (G : Matrix Ix4 Ix4 ℝ) :
    (G.updateRow 0 (Pi.single 0 1)).det=(Matrix.of (fun i j : Ix3=>G i.succ j.succ)).det := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [Matrix.updateRow_apply,Pi.single_apply,Matrix.submatrix,Fin.succAbove_zero]

theorem rest_mass_true_foliation_spacetime_volume_is_lapse_times_spatial
    (G : Cov2) (n : SpaceTimeModel→SpaceTimeModel) (N : SpaceTimeModel→ℝ)
    (x : SpaceTimeModel) (M : MetricConnectionAt G x)
    (Lor : (G x).det<0) (N0 : 0<N x)
    (unit : chartB G x (n x) (n x)= -1)
    (lower : ∀ i : Ix4,writtenKillingOne G n x i=if i=0 then -N x else 0) :
    chartVolumeDensity G x=N x*Real.sqrt (restMassPhysicalSpatialBlock G x).det := by
  let g := G x
  let h := restMassPhysicalSpatialBlock G x
  let v := fun i : Ix4=>n x i
  let ℓ := fun i : Ix4=>(if i=0 then -N x else 0)
  have gut : IsUnit g.det := isUnit_iff_ne_zero.mpr Lor.ne
  have C : g*ᵥv=ℓ := by
    funext i
    have B : ∑ j : Ix4,g i j*v j=chartB G x (n x) (eAxis i) := by
      have E : chartB G x (n x) (eAxis i)=∑ j : Ix4,v j*chartB G x (eAxis j) (eAxis i) := by
        let L := (ContinuousLinearMap.apply ℝ ℝ (eAxis i)).comp (chartB G x)
        have P := congrArg L (sum_smul_eAxis (n x))
        simp only [map_sum,map_smul,smul_eq_mul] at P
        exact P.symm
      rw [E]
      refine Finset.sum_congr rfl (fun j _=>?_ )
      rw [M.symm (eAxis j) (eAxis i),chartB_axes]
      change _=v j*g i j
      exact mul_comm _ _
    exact B.trans (lower i)
  have D : g⁻¹ *ᵥℓ=v := by rw [←C,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ gut,Matrix.one_mulVec]
  have D0 := congrFun D (0:Ix4)
  change (∑ i : Ix4,g⁻¹ 0 i*ℓ i)=v 0 at D0
  rw [Finset.sum_eq_single 0] at D0
  rotate_left
  · intro i _ hi
    rw [show ℓ i=0 from ite_eq_right hi,mul_zero]
  · simp
  have v0 : -N x*v 0= -1 :=
    (rest_mass_foliation_normal_covector_reads_time G n N x (n x) lower).symm.trans unit
  have d0 : g⁻¹ 0 0= -(1/(N x)^2) := by
    change g⁻¹ 0 0*(-N x)=v 0 at D0
    rw [←neg_div]
    apply (eq_div_iff (pow_ne_zero _ N0.ne')).2
    calc
      _ = -(N x*(g⁻¹ 0 0*(-N x))) := by ring
      _ = -1 := by rw [D0]; nlinarith only [v0]
  have d1 : g⁻¹ 0 0=g.det⁻¹*h.det := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
    change g.det⁻¹*g.adjugate 0 0=_
    rw [Matrix.adjugate_apply,rest_mass_ADM_spatial_minor_reads_same_matrix]
    rfl
  have hd : -g.det=(N x)^2*h.det := by
    calc
      -g.det=(N x)^2*(g.det*(-(1/(N x)^2))) := by field_simp [N0.ne']
      _=(N x)^2*(g.det*(g.det⁻¹*h.det)) := by rw [←d0,d1]
      _=(N x)^2*h.det := by
        rw [←mul_assoc g.det,mul_inv_cancel₀ (show g.det≠0 from Lor.ne),one_mul]
  change Real.sqrt |g.det|=N x*Real.sqrt h.det
  rw [abs_of_neg Lor,hd,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos N0]

#print axioms rest_mass_ADM_spatial_minor_reads_same_matrix
#print axioms rest_mass_true_foliation_spacetime_volume_is_lapse_times_spatial
end
end EMClassification.Tod3.RestHarmonic
