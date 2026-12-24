import integration_tod3.PairedFluxActualOuterEPlusWeakLimit
import integration_tod3.SpinActualPhysicalScalarTransportResidual

/-! The exact same weak outer graph has |X/N|_h²=|V|_G².
Its electric slot uses the actual moving coframe; no estimate on
second or third derivatives of the height is used here. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000

theorem actual_spin_physical_quadratic_reads_dot_mulVec
    (g : Matrix Ix3 Ix3 ℝ) (v : V3) :
    spinPhysicalQuadratic g v=dot3 v (g.mulVec v) := by
  simp only [spinPhysicalQuadratic,dot3,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem actual_spin_transpose_pairing_mulVec (A : Matrix Ix3 Ix3 ℝ) (d w : V3) :
    dot3 (A.transpose.mulVec d) w=dot3 d (A.mulVec w) := by
  simp only [dot3,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Fin.sum_univ_three]
  ring

theorem actual_spin_physical_frame_norm_same_metric
    (g : Matrix Ix3 Ix3 ℝ) (w : V3)
    (sy : ∀ i j,g i j=g j i) (po : ∀ v : V3,v≠0→0<spinPhysicalQuadratic g v) :
    sq3 ((actualSpinCoframe g).mulVec w)=spinPhysicalQuadratic g w := by
  let C := actualSpinCoframe g
  have J := (actual_spin_coframe_gram_positive g sy po).1
  change C.transpose*C=g at J
  change dot3 (C.mulVec w) (C.mulVec w)=_
  calc
    _=dot3 (C.transpose.mulVec (C.mulVec w)) w := by
      rw [actual_spin_transpose_pairing_mulVec]
    _=dot3 (g.mulVec w) w := by rw [Matrix.mulVec_mulVec,J]
    _=spinPhysicalQuadratic g w := by
      rw [actual_spin_physical_quadratic_reads_dot_mulVec]
      simp only [dot3]
      ring

theorem actual_spin_same_graph_normalized_shift_exact
    (h G : Matrix Ix3 Ix3 ℝ) (V v X : V3) (Λ w N : ℝ)
    (Λ₀ : Λ≠0) (w₀ : w≠0)
    (raised : G.mulVec v=V)
    (metric : ∀ i j,h i j=G i j-V i*V j)
    (shift : X= (-(Λ*w^2)) • v) (lapse : N=Λ*w)
    (pressure : (1-dot3 V v)*w^2=1)
    (sy : ∀ i j,h i j=h j i) (po : ∀ v : V3,v≠0→0<spinPhysicalQuadratic h v) :
    sq3 (N⁻¹ • ((actualSpinCoframe h).mulVec X))=dot3 V v := by
  let q := dot3 V v
  let C := actualSpinCoframe h
  have pv : h.mulVec v=(1-q) • V := by
    funext i
    change ∑ j,h i j*v j=(1-q)*V i
    simp only [metric,sub_mul,Finset.sum_sub_distrib]
    have D : ∑ j,G i j*v j=V i := congrFun raised i
    have Q : ∑ j,V i*V j*v j=V i*q := by
      simp only [q,dot3,Fin.sum_univ_three]
      ring
    rw [D,Q]
    ring
  have Hq : spinPhysicalQuadratic h v=(1-q)*q := by
    rw [actual_spin_physical_quadratic_reads_dot_mulVec,pv]
    simp only [q,dot3,Pi.smul_apply,smul_eq_mul]
    ring
  have sx : N⁻¹ • X=(-w) • v := by
    rw [shift,lapse,smul_smul]
    congr 1
    field_simp [Λ₀,w₀]
  change sq3 (N⁻¹ • C.mulVec X)=q
  rw [←Matrix.mulVec_smul,sx,Matrix.mulVec_smul,actual_outer_sq3_scale,
      actual_spin_physical_frame_norm_same_metric h v sy po,Hq]
  change (1-q)*w^2=1 at pressure
  linear_combination q*pressure

theorem actual_spin_native_directional_derivative_transfers
    (h : SpatialCov2) (f : SpaceModel→ℝ) (x w : SpaceModel)
    (sy : ∀ i j,h x i j=h x j i)
    (po : ∀ V : V3,V≠0→0<spinPhysicalQuadratic (h x) V) :
    dot3 (actualNativeFrameD h f x) ((actualSpinCoframe (h x)).mulVec w.ofLp)=(fderiv ℝ f x) w := by
  let d := fun i=>normCutSpatialPartial f x i
  let C := actualSpinCoframe (h x)
  let V := actualSpinFrame (h x)
  change dot3 (V.transpose.mulVec d) (C.mulVec w.ofLp)=_
  rw [actual_spin_transpose_pairing_mulVec,Matrix.mulVec_mulVec]
  have VC := (actual_spin_coframe_dual_exact (h x) sy po).2
  change V*C=1 at VC
  rw [VC,Matrix.one_mulVec]
  nth_rw 2 [←sum_smul_endUnitAxis w]
  rw [map_sum]
  unfold d normCutSpatialPartial dot3
  simp only [map_smul,smul_eq_mul,Fin.sum_univ_three]
  ring

#print axioms actual_spin_physical_quadratic_reads_dot_mulVec
#print axioms actual_spin_transpose_pairing_mulVec
#print axioms actual_spin_physical_frame_norm_same_metric
#print axioms actual_spin_same_graph_normalized_shift_exact
#print axioms actual_spin_native_directional_derivative_transfers
end
end EMClassification.Tod3.SpinEnd