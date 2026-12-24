
import TOD2_REALIZATION_KN_ACTUAL_COMPACT_PROFILE_HAS_TRUE_FAR_ROOM_R4
import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2
import CLASSIFICATION_TARGET_G_R2

/-! The exact compact metric block separate from its native chart
transport. All determinant and inverse coefficients below belong
to this single matrix; at the boundary it is precisely Minkowski. -/
namespace EMClassification.KNConverse
open Set Function Metric Matrix ConverseGlue
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2050000
local notation "Mat4" => Matrix Ix4 Ix4 ℝ

def knActualCompactMetricSlots (P:Parameters) (q:ℝ) (n:Spatial) : Matrix Ix4 Ix4 ℝ :=
  fun i j=>Fin.cases (Fin.cases (-1+q*(knActualShiftedCompactPotential P q/knActualShiftedCompactSigma P q n))
      (fun b:Ix3=>q^2*knActualShiftedCompactMixedQuadratic P q n b) j)
    (fun a:Ix3=>Fin.cases (q^2*knActualShiftedCompactMixedQuadratic P q n a)
      (fun b:Ix3=>(if a=b then 1 else 0)+q*knActualShiftedCompactSpatialLinear P q n a b) j) i

def knActualCompactWrittenMetric (P:Parameters) : Cov2 :=
  fun z=>knActualCompactMetricSlots P (‖spatialOf z‖⁻¹) (WithLp.ofLp (originalActualEuclideanDirection (spatialOf z)))


def knActualCompactPhysicalMatrix (P:Parameters) (z:ℝ×SpaceModel) : Mat4 :=
  knActualCompactMetricSlots P z.1 (WithLp.ofLp z.2)

def knActualCompactPhysicalSpatialBlock (P:Parameters) (z:ℝ×SpaceModel) : Matrix Ix3 Ix3 ℝ :=
  fun i j=>knActualCompactPhysicalMatrix P z i.succ j.succ

theorem kn_actual_compact_matrix_known_flat_boundary (P:Parameters) (n:SpaceModel) :
    let A:=knActualCompactPhysicalMatrix P (0,n)
    A=Matrix.diagonal (fun i:Ix4=>if i=0 then (-1:ℝ) else 1) ∧
    A.det= -1 ∧ (A⁻¹) 0 0= -1∧knActualCompactPhysicalSpatialBlock P (0,n)=1 := by
  intro A
  let d:=fun i:Ix4=>if i=0 then (-1:ℝ) else 1
  have Eq : A=Matrix.diagonal d:=by
    ext i j
    refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j
    all_goals simp [A,d,knActualCompactPhysicalMatrix,knActualCompactMetricSlots,Matrix.diagonal_apply]
    exact Ne.symm (Fin.succ_ne_zero _)
  have Dt:(Matrix.diagonal d).det= -1:=by
    rw [Matrix.det_diagonal,Fin.prod_univ_succ]
    simp [d,Fin.succ_ne_zero]
  have I : Matrix.diagonal d*Matrix.diagonal d=1:=by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases a:i=j
    · subst j
      by_cases b:i=0 <;> simp [d,b]
    · simp [a]
  have V : (Matrix.diagonal d)⁻¹=Matrix.diagonal d:=by
    calc
      _=(Matrix.diagonal d)⁻¹*1:=(mul_one _).symm
      _=(Matrix.diagonal d)⁻¹*(Matrix.diagonal d*Matrix.diagonal d):=by rw [I]
      _=_:=by rw [←mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [Dt]; norm_num)),one_mul]
  refine ⟨Eq,by rw [Eq]; exact Dt,?_,?_⟩
  · rw [Eq,V]
    simp [d]
  · ext i j
    change A i.succ j.succ=_
    rw [Eq]
    simp [d,Matrix.diagonal_apply,Matrix.one_apply,Fin.succ_ne_zero]

theorem kn_actual_compact_matrix_all_coefficients_smooth (P:Parameters) (i j:Ix4) :
    ContDiffOn ℝ ∞ (fun z:ℝ×SpaceModel=>knActualCompactPhysicalMatrix P z i j)
      (knActualFarProfileRoom P) := by
  let W:=knActualFarProfileRoom P
  let S:=fun z:ℝ×SpaceModel=>knActualShiftedCompactSigma P z.1 (WithLp.ofLp z.2)
  let A:=fun z:ℝ×SpaceModel=>knActualShiftedCompactPotential P z.1
  have Q:ContDiffOn ℝ ∞ (Prod.fst:ℝ×SpaceModel→ℝ) W:=contDiff_fst.contDiffOn
  have Sq : ContDiff ℝ ∞ S:=by unfold S knActualShiftedCompactSigma; fun_prop
  have Aq : ContDiff ℝ ∞ A:=by unfold A knActualShiftedCompactPotential; fun_prop
  have T : ContDiffOn ℝ ∞ (fun z=>A z/S z) W:=Aq.contDiffOn.div Sq.contDiffOn (fun _ h=>h.1)
  refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j
  · exact contDiffOn_const.add (Q.mul T)
  · exact (Q.pow 2).mul (kn_actual_same_cartesian_compact_profiles_are_smooth P b b).2
  · exact (Q.pow 2).mul (kn_actual_same_cartesian_compact_profiles_are_smooth P a a).2
  · exact contDiffOn_const.add (Q.mul (kn_actual_same_cartesian_compact_profiles_are_smooth P a b).1)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_compact_matrix_known_flat_boundary
#print axioms EMClassification.KNConverse.kn_actual_compact_matrix_all_coefficients_smooth
