import TOD2_NORM_PHYSICAL_FRAME_TRACE_R5
import TOD2_NORM_ORIGINAL_INVERSE_ASYMPTOTIC_FRAME

/-! Work throughout in the original (n,J e_i) frame.
Its inverse spatial block, rather than a new orthonormal
extension, gives the actual Ricci trace and leaves the two
normal curvature slots as the sole unknowns. -/
namespace EMClassification
open Matrix Set Filter Function
open scoped BigOperators Matrix ContDiff Topology Manifold
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4500
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem norm_axis_trace_in_any_expanding_basis
    (A : F→ₗ[ℝ]F) (e : Ix4→F) (φ : Ix4→F→ₗ[ℝ]ℝ)
    (expand : ∀v:F,v=∑k,φ k v • e k) :
    normAxisTrace A=∑k,φ k (A (e k)) := by
  have at_axis (i : Ix4) : (A (eAxis i)) i=∑k,φ k (eAxis i)*(A (e k)) i := by
    let ev : F→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix4=>ℝ) i
    have eq := congrArg (fun y : F=>ev (A y)) (expand (eAxis i))
    simp only [map_sum,map_smul,smul_eq_mul] at eq
    exact eq
  unfold normAxisTrace
  simp_rw [at_axis]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  conv_rhs => rw [←sum_smul_eAxis (A (e k))]
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

def normCutDualFrameRow (G : Cov2) (z : F) (h : Matrix Ix3 Ix3 ℝ)
    (e : Ix4→F) : Ix4→F→ₗ[ℝ]ℝ :=
  let row (k : Ix4) := ((chartB G z).flip (e k)).toLinearMap
  Fin.cases (-row 0) (fun i=>∑k:Ix3,h⁻¹ i k • row k.succ)

theorem norm_cut_dual_frame_read_negative (G : Cov2) (z : F) (h : Matrix Ix3 Ix3 ℝ) (e : Ix4→F)
    (v : F) : normCutDualFrameRow G z h e 0 v= -chartB G z v (e 0) := rfl

theorem norm_cut_dual_frame_read_spatial (G : Cov2) (z : F) (h : Matrix Ix3 Ix3 ℝ) (e : Ix4→F)
    (v : F) (i : Ix3) :
    normCutDualFrameRow G z h e i.succ v=∑j:Ix3,h⁻¹ i j*chartB G z v (e j.succ) := by
  change (∑j:Ix3,h⁻¹ i j • ((chartB G z).flip (e j.succ)).toLinearMap) v=_
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rfl

theorem norm_cut_original_dual_frame_expansion
    (G : Cov2) (j : E→F) (h : SpatialCov2) (x : E) (N : F)
    (M : MetricConnectionAt G (j x))
    (hN : chartB G (j x) N N= -1)
    (orth : ∀u,chartB G (j x) N (fderiv ℝ j x u)=0)
    (eh : ∀i k,h x i k=immersionMetric G j x (endUnitAxis i) (endUnitAxis k))
    (inv : IsUnit (h x).det) :
    let e : Ix4→F := Fin.cases N (fun i=>(fderiv ℝ j x) (endUnitAxis i))
    ∀w:F,w=∑k,normCutDualFrameRow G (j x) (h x) e k w • e k := by
  intro e w
  have read (a : Ix4) : normCutDualFrameRow G (j x) (h x) e a w=normTrueFrameUpper G j h x N w a := by
    induction a using Fin.cases with
    | zero => rfl
    | succ a => rw [norm_cut_dual_frame_read_spatial];rfl
  simp_rw [read]
  exact norm_original_upper_components_expand_same_vector G j h x N w M hN orth eh inv


end
end EMClassification
#print axioms EMClassification.norm_axis_trace_in_any_expanding_basis
#print axioms EMClassification.norm_cut_dual_frame_read_negative
#print axioms EMClassification.norm_cut_dual_frame_read_spatial
#print axioms EMClassification.norm_cut_original_dual_frame_expansion