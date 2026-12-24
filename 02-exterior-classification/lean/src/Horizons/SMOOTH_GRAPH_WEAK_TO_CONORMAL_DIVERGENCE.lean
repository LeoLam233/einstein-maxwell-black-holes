import TOD6_HORIZON_ACTUAL_GRAPH_CONORMAL_SPATIAL_FLUX_R2
import TOD6_HORIZON_ACTUAL_SMOOTH_DIVERGENCE_FROM_WEAK_R3

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

theorem horizon_actual_conormal_spatial_divergence_from_graph_weak
    (G : Cov2) (b : SpaceModel → ℝ) {O : Set SpaceModel} (hO : IsOpen O)
    (hb : ContDiffOn ℝ 1 b O) :
    let X := fun x : SpaceModel => fluxBoxFrame 1 (by norm_num) (b x,x)
    let k := chartGradient G (horizonActualGraphDefining b)
    let W := fun (i : Fin 3) x => chartVolumeDensity G (X x)*k (X x) i.succ
    (∀ x ∈ O, ((G (X x))⁻¹).transpose = (G (X x))⁻¹) →
    (∀ i, ContDiffOn ℝ 1 (W i) O) →
    (∀ ψ : SpaceModel → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ O →
      (∫ x, ∑ i : Fin 3, ((∑ j : Fin 3, horizonPhysicalGraphA G x i (b x) j*
        fderiv ℝ b x (nullAreaWrittenAxis j))+horizonPhysicalGraphC G x i (b x))*
        fderiv ℝ ψ x (nullAreaWrittenAxis i)) = 0) →
    EqOn (fun x => ∑ i : Fin 3, fderiv ℝ (W i) x (nullAreaWrittenAxis i)) 0 O := by
  dsimp only
  intro hInv hW hWeak
  let X := fun x : SpaceModel => fluxBoxFrame 1 (by norm_num) (b x,x)
  let k := chartGradient G (horizonActualGraphDefining b)
  let W := fun (i : Fin 3) x => chartVolumeDensity G (X x)*k (X x) i.succ
  apply horizon_true_spatial_divergence_zero_of_weak W nullAreaWrittenAxis hO hW
  intro ψ hψ _ hS
  have hI := hWeak ψ hψ hS
  have hEq :
      (∫ x, ∑ i : Fin 3, ((∑ j : Fin 3, horizonPhysicalGraphA G x i (b x) j*
        fderiv ℝ b x (nullAreaWrittenAxis j))+horizonPhysicalGraphC G x i (b x))*
        fderiv ℝ ψ x (nullAreaWrittenAxis i)) =
      -(∫ x, ∑ i : Fin 3, W i x*fderiv ℝ ψ x (nullAreaWrittenAxis i)) := by
    rw [← integral_neg]
    simp_rw [← Finset.sum_neg_distrib]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    apply Finset.sum_congr rfl
    intro i _
    by_cases hx : x ∈ O
    · have hd := ((hb x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by norm_num)
      rw [horizon_actual_graph_conormal_spatial_flux G b x hd (hInv x hx)]
      ring
    · have hD : fderiv ℝ ψ x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (hS (tsupport_fderiv_subset ℝ h)))
      simp [hD]
  exact neg_eq_zero.mp (hEq.symm.trans hI)

end
end EMClassification
#print axioms EMClassification.horizon_actual_conormal_spatial_divergence_from_graph_weak
