import TOD2_NORM_ORIGINAL_ORTHO_DUAL_READ_R5
import TOD2_NORM_ORIGINAL_TAIL_HAMILTONIAN
import TOD2_NORM_INTRINSIC_CURVATURE_PRICE_R3

/-! Transfer any same physical bilinear slot from the actual
normal-adapted orthonormal frame to the ordinary original-cut
frame using only its bounded tangible h coefficients. This
applies identically to Ricci and the actual Maxwell two-form. -/
namespace EMClassification
open Matrix Set Filter Function
open scoped BigOperators Matrix ContDiff Topology Manifold
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 4240
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem norm_original_actual_tensor_back_to_coordinate_frame
    (G P : Cov2) (j : E→F) (h : SpatialCov2) (x : E) (N : F)
    (M : MetricConnectionAt G (j x))
    (hN : chartB G (j x) N N= -1)
    (orth : ∀u,chartB G (j x) N (fderiv ℝ j x u)=0)
    (eh : ∀i k,h x i k=immersionMetric G j x (endUnitAxis i) (endUnitAxis k))
    (hB : ∀i k,|h x i k|≤2) (u : Ix3→E) (ub : ∀i,‖u i‖≤2)
    (eo : ∀a b,chartB G (j x) (Fin.cases N (fun i=>(fderiv ℝ j x) (u i)) a)
      (Fin.cases N (fun i=>(fderiv ℝ j x) (u i)) b)=normDFrame a b)
    (D : ℝ)
    (physical : let e:Ix4→F:=Fin.cases N (fun i=>(fderiv ℝ j x) (u i))
      ∀a b,|normFramePullMat (normFrameRows e) (P (j x)) a b|≤D) :
    let e : Ix4→F := Fin.cases N (fun i=>(fderiv ℝ j x) (endUnitAxis i))
    ∀a b,|normFramePullMat (normFrameRows e) (P (j x)) a b|≤48^2*D := by
  intro v a b
  let J := fderiv ℝ j x
  let e : Ix4→F := Fin.cases N (fun i=>J (u i))
  let g := chartB G (j x)
  let B := chartB P (j x)
  let A : Ix4→Ix4→ℝ := fun i k=>normFrameSign k*g (e k) (v i)
  have price : ∀i k,|A i k|≤12 := by
    intro i k
    have ses : |normFrameSign k|=1 := by unfold normFrameSign; split <;> norm_num
    change |normFrameSign k*g (e k) (v i)|≤_
    rw [abs_mul,ses,one_mul]
    induction i using Fin.cases <;> induction k using Fin.cases
    · change |g N N|≤_
      rw [hN]
      norm_num
    · change |g (J (u _)) N|≤_
      rw [M.symm _ N,orth,abs_zero]
      norm_num
    · change |g N (J (endUnitAxis _))|≤_
      rw [orth,abs_zero]
      norm_num
    · rename_i i k
      change |chartB G (j x) (J (u k)) (J (endUnitAxis i))|≤_
      rw [←norm_cut_true_metric_all_slots G j h x (u k) (endUnitAxis i) eh,norm_cut_matrix_pair_left_slots]
      have small (a : Ix3) : |u k a|≤2 := by
        have B : |u k a|≤‖u k‖ := by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (u k) a)
        exact B.trans (ub k)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤∑_a:Ix3,(2:ℝ)*2 := Finset.sum_le_sum (fun a _=>by
          rw [abs_mul]
          exact mul_le_mul (hB a i) (small a) (abs_nonneg _) (by norm_num))
        _ = _ := by norm_num
  have exp (i : Ix4) : v i=∑k,A i k • e k :=
    norm_actual_orthonormal_frame_same_metric_expand G (j x) e eo (v i)
  have pdata (k l : Ix4) : |B (e k) (e l)|≤D := by
    change |chartB P (j x) (e k) (e l)|≤_
    rw [←norm_frame_pull_reads_actual_cov P (j x) e k l]
    exact physical k l
  rw [norm_frame_pull_reads_actual_cov P (j x) v a b]
  exact (norm_actual_covariant_bilinear_price_of_expansions B e (v a) (v b) (A a) (A b)
    (exp a) (exp b) 12 D (by norm_num) (price a) (price b) pdata).trans_eq (by ring)

end
end EMClassification
#print axioms EMClassification.norm_original_actual_tensor_back_to_coordinate_frame

