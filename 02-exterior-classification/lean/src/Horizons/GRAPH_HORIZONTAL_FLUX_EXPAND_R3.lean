import NULL_AREA_GRADIENT_READ
import TOD6_AFFINE_GRAPH_POINT_FLUX

open Set Function
open scoped BigOperators
namespace EMClassification
noncomputable section

/-- In an original affine graph chart, the weak tested conormal is
exactly the horizontal in-divergence flux, including its mixed
vertical coefficient, with the matrix indices written explicitly. -/
theorem horizon_graph_horizontal_flux_expand
    (G : Cov2) (φ : SpaceTimeModel → ℝ) (z : SpaceTimeModel)
    (db dψ : Fin 3 → ℝ)
    (h0 : chartPartial φ z 0 = 0)
    (hsp : ∀ j : Fin 3, chartPartial φ z j.succ = dψ j) :
    let V := chartGradient G φ z
    let A := fun i j : Fin 3 => chartVolumeDensity G z * ((G z)⁻¹) i.succ j.succ
    let C := fun j : Fin 3 => -(chartVolumeDensity G z * ((G z)⁻¹) 0 j.succ)
    chartVolumeDensity G z * (V 0 - ∑ i : Fin 3, db i * V i.succ) =
      -(∑ j : Fin 3, ((∑ i : Fin 3, A i j * db i)+C j)*dψ j) := by
  dsimp only
  let g := (G z)⁻¹
  let ρ := chartVolumeDensity G z
  have hv (i : Ix4) : chartGradient G φ z i = ∑ j : Fin 3, g i j.succ * dψ j := by
    change (g.mulVec (fun j => chartPartial φ z j)) i = _
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,h0,mul_zero,zero_add]
    exact Finset.sum_congr rfl (fun j _ => by rw [hsp])
  let R : Fin 3 → ℝ := fun j => g 0 j.succ
  let M : Fin 3 → Fin 3 → ℝ := fun i j => g i.succ j.succ
  let Y : Fin 3 → ℝ := fun i => ∑ j, M i j*dψ j
  have hy : (fun i : Fin 3 => chartGradient G φ z i.succ) = Y := funext fun i => hv i.succ
  change ρ*(chartGradient G φ z 0 - ∑ i, db i*chartGradient G φ z i.succ) =
    -(∑ j, ((∑ i, (ρ*M i j)*db i)+ -(ρ*R j))*dψ j)
  rw [hv 0]
  have hY : (∑ i, db i*chartGradient G φ z i.succ) = ∑ i, db i*Y i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [congrFun hy i]
  rw [hY]
  have hS : (∑ i, db i*Y i) = ∑ j, (∑ i, M i j*db i)*dψ j := by
    unfold Y
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hS]
  rw [show (fun j : Fin 3 => g 0 j.succ*dψ j) = fun j => R j*dψ j from rfl]
  rw [mul_sub,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hM : (∑ i, (ρ*M i j)*db i) = ρ*(∑ i, M i j*db i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hM]
  ring

end
end EMClassification
#print axioms EMClassification.horizon_graph_horizontal_flux_expand

