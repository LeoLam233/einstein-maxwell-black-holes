import TOD6_HORIZON_GRAPH_DIFFERENCE_WEAK_LOCAL
import TOD6_HORIZON_FULL_HORIZONTAL_PHYSICAL_FLUX_R2

open Set Filter Function MeasureTheory
open scoped BigOperators
namespace EMClassification
noncomputable section

/-- Restrict the graph comparison to the genuine physical base open
set. Outside it neither the height interpolation nor metric
differentiability is presumed. -/
theorem horizon_physical_graph_comparison_weak
    (μ : Measure SpaceModel) (G : Cov2)
    (b w ψ : SpaceModel → ℝ) (O : SpaceModel → Set ℝ)
    (hSeg : ∀ᵐ x ∂μ, ∀ θ ∈ uIcc (0:ℝ) 1, b x+θ*(w x-b x) ∈ O x)
    (hAc : ∀ᵐ x ∂μ, ∀ i j y, y ∈ O x →
      ContDiffAt ℝ 1 (fun u => horizonPhysicalGraphA G x i u j) y)
    (hCc : ∀ᵐ x ∂μ, ∀ i y, y ∈ O x → ContDiffAt ℝ 1 (horizonPhysicalGraphC G x i) y) :
    let A := horizonPhysicalGraphA G
    let C := horizonPhysicalGraphC G
    let db := fun x i => fderiv ℝ b x (nullAreaWrittenAxis i)
    let dw := fun x i => fderiv ℝ w x (nullAreaWrittenAxis i)
    let dψ := fun x i => fderiv ℝ ψ x (nullAreaWrittenAxis i)
    let F := fun (z : SpaceModel → ℝ) (dz : SpaceModel → Fin 3 → ℝ) (x : SpaceModel) => ∑ i : Fin 3, ((∑ j : Fin 3, A x i (z x) j*dz x j)+C x i (z x))*dψ x i
    let drift := fun x i => ∫ θ in (0:ℝ)..1,
      (∑ j, deriv (fun u => A x i u j) (b x+θ*(w x-b x))*dw x j)+
      deriv (C x i) (b x+θ*(w x-b x))
    (∀ᵐ x ∂μ, DifferentiableAt ℝ b x ∧ DifferentiableAt ℝ w x) →
    Integrable (F b db) μ → Integrable (F w dw) μ →
    (∫ x, F b db x ∂μ) ≤ 0 → (∫ x, F w dw x ∂μ) = 0 →
    0 ≤ ∫ x, ∑ i : Fin 3, ((∑ j : Fin 3, A x i (b x) j*
        fderiv ℝ (w-b) x (nullAreaWrittenAxis j)) + drift x i*(w x-b x))*dψ x i ∂μ := by
  dsimp only
  intro hDiff hB hW hSub hSol
  let A := horizonPhysicalGraphA G
  let C := horizonPhysicalGraphC G
  let db := fun x i => fderiv ℝ b x (nullAreaWrittenAxis i)
  let dw := fun x i => fderiv ℝ w x (nullAreaWrittenAxis i)
  let dψ := fun x i => fderiv ℝ ψ x (nullAreaWrittenAxis i)
  let F := fun (z : SpaceModel → ℝ) (dz : SpaceModel → Fin 3 → ℝ) (x : SpaceModel) => ∑ i : Fin 3, ((∑ j : Fin 3, A x i (z x) j*dz x j)+C x i (z x))*dψ x i
  let drift := fun x i => ∫ θ in (0:ℝ)..1,
      (∑ j, deriv (fun u => A x i u j) (b x+θ*(w x-b x))*dw x j)+
      deriv (C x i) (b x+θ*(w x-b x))
  have hEq : (fun x => F w dw x-F b db x) =ᵐ[μ] fun x =>
      ∑ i : Fin 3, ((∑ j : Fin 3, A x i (b x) j*
        fderiv ℝ (w-b) x (nullAreaWrittenAxis j)) + drift x i*(w x-b x))*dψ x i := by
    filter_upwards [hSeg,hAc,hCc,hDiff] with x hs ha hc hd
    change (∑ i, ((∑ j, A x i (w x) j*dw x j)+C x i (w x))*dψ x i) -
      (∑ i, ((∑ j, A x i (b x) j*db x j)+C x i (b x))*dψ x i) = _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul]
    rw [horizonGraph_flux_difference_local (A x i) (C x i) (b x) (w x) (db x) (dw x)
      (O x) hs (ha i) (hc i)]
    simp only [fderiv_sub hd.2 hd.1,sub_apply,dw,db,drift]
  rw [← integral_congr_ae hEq,integral_sub hW hB,hSol]
  linarith only [hSub]

end
end EMClassification
#print axioms EMClassification.horizon_physical_graph_comparison_weak