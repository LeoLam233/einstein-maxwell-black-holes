import integration_tod3.SpinActualOuterGraphShiftFrame
import integration_tod3.PairedFluxActualOuterPhysicalLapseShiftRate

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix SpinClifford SwitchedFlux PairedGeometry EMClassification.PairedFlux
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000

theorem actual_spin_the_true_graph_slope_bounds_the_normalized_physical_shift_quadratically_without_using_a_lapse_only_comparison
    (h G γ:SpinRealMatrix) (V v X:V3) (Λ w N u:ℝ)
    (lp:0<Λ) (wp:0<w) (up:0≤u) (unit:IsUnit γ.det) (inv:∀i j,|(γ⁻¹) i j|≤2)
    (registered:γ=Λ^2 • G) (raise:G.mulVec v=V) (slope:∀i,|V i|≤u)
    (graph:∀i j,h i j=G i j-V i*V j) (shift:X=(-(Λ*w^2)) • v) (lapse:N=Λ*w)
    (pressure:(1-dot3 V v)*w^2=1)
    (sy:∀i j,h i j=h j i) (pos:∀z:V3,z≠0→0<spinPhysicalQuadratic h z):
    sq3 (N⁻¹ • (actualSpinCoframe h).mulVec X)≤(5*Λ*u)^2:=by
  have equation:γ.mulVec v=Λ^2 • V:=by rw [registered,Matrix.smul_mulVec,raise]
  have solve:v=Λ^2 • (γ⁻¹).mulVec V:=by
    rw [←Matrix.mulVec_smul,←equation,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul γ unit,Matrix.one_mulVec]
  have price (i:Ix3):|(γ⁻¹).mulVec V i|≤6*u:=by
    have term (j:Ix3):|(γ⁻¹) i j*V j|≤2*u:=by rw [abs_mul];exact mul_le_mul (inv _ _) (slope _) (abs_nonneg _) (by norm_num)
    change |∑j,(γ⁻¹) i j*V j|≤_
    rw [Fin.sum_univ_three]
    exact (abs_add_le _ _).trans (by linarith only [abs_add_le ((γ⁻¹) i 0*V 0) ((γ⁻¹) i 1*V 1),term 0,term 1,term 2])
  have ve (i:Ix3):|v i|≤Λ^2*(6*u):=by
    rw [solve];change |Λ^2*((γ⁻¹).mulVec V i)|≤_
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (price i) (sq_nonneg _)
  have each (i:Ix3):V i*v i≤u*(Λ^2*(6*u)):=by
    calc _≤|V i*v i|:=le_abs_self _
         _≤_:=by rw [abs_mul];exact mul_le_mul (slope i) (ve i) (abs_nonneg _) up
  rw [actual_spin_same_graph_normalized_shift_exact h G V v X Λ w N lp.ne' wp.ne' raise graph shift lapse pressure sy pos]
  unfold dot3
  nlinarith only [each 0,each 1,each 2,mul_nonneg (sq_nonneg Λ) (sq_nonneg u)]

#print axioms actual_spin_the_true_graph_slope_bounds_the_normalized_physical_shift_quadratically_without_using_a_lapse_only_comparison
end
end EMClassification.Tod3.SpinEnd
