import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_WRITTEN_INVERSE_ATLAS_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_LOCAL_LIFT_WRITTEN_VELOCITY

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The exact inverse used to lift the original timelike piece is
differentiable in the chosen ambient writing, at every regular
parameter point, not only at the central rest state. -/
theorem horizon_tube_written_inverse_with_regular_inverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (ψ : E → SpaceTimeModel) (q : E)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ SpaceTimeModel)
    (hD : ContDiffAt ℝ (1+1) ψ q)
    (hI : Injective (fderiv ℝ ψ q)) :
    ∃ e : OpenPartialHomeomorph E SpaceTimeModel,
      (∀ x, e x = ψ x) ∧ q ∈ e.source ∧ ψ q ∈ e.target ∧
        ContDiffAt ℝ (1+1) e.symm (ψ q) := by
  let J := fderiv ℝ ψ q
  have hJ : Injective J := hI
  have hS : Surjective J :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=J.toLinearMap) hdim).mp hJ
  let L : E ≃L[ℝ] SpaceTimeModel :=
    (LinearEquiv.ofBijective J.toLinearMap ⟨hJ,hS⟩).toContinuousLinearEquiv
  have hδ : HasFDerivAt ψ L.toContinuousLinearMap q :=
    (hD.differentiableAt (by norm_num)).hasFDerivAt
  let e := hD.toOpenPartialHomeomorph ψ hδ (by decide)
  exact ⟨e,fun _ => rfl,hD.mem_toOpenPartialHomeomorph_source hδ (by decide),
    hD.image_mem_toOpenPartialHomeomorph_target hδ (by decide),
    hD.to_localInverse hδ (by decide)⟩

theorem horizon_tube_written_interior_lift_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (ψ : E → SpaceTimeModel) (ℓ : ℝ → E)
    (g : ℝ → SpaceTimeModel) (a t : ℝ) (w : SpaceTimeModel)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ SpaceTimeModel)
    (ht : t ∈ Ioo (0:ℝ) a)
    (hD : ContDiffAt ℝ (1+1) ψ (ℓ t)) (hI : Injective (fderiv ℝ ψ (ℓ t)))
    (hℓ : ContinuousOn ℓ (Ico (0:ℝ) a))
    (hEq : EqOn (ψ ∘ ℓ) g (Ico (0:ℝ) a)) (hg : HasDerivAt g w t) :
    ∃ v, HasDerivAt ℓ v t ∧ fderiv ℝ ψ (ℓ t) v = w := by
  obtain ⟨e,he,hs,_,hInv⟩ := horizon_tube_written_inverse_with_regular_inverse ψ (ℓ t) hdim hD hI
  have hMem : Ico (0:ℝ) a ∈ 𝓝 t :=
    mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun _ hz => ⟨hz.1.le,hz.2⟩)
  have ht' : t ∈ Ico (0:ℝ) a := ⟨ht.1.le,ht.2⟩
  have hEq' : ψ ∘ ℓ =ᶠ[𝓝 t] g := Filter.mem_of_superset hMem hEq
  have hI' : DifferentiableAt ℝ e.symm (g t) := by
    rw [← hEq ht']
    exact hInv.differentiableAt (by norm_num)
  exact ⟨_,horizon_actual_local_lift_written_velocity e ψ ℓ g t w
    ((hℓ t ht').continuousAt hMem) hs (fun x _ => he x) hEq'
    (hD.differentiableAt (by norm_num)) hI' hg⟩

end
end EMClassification
#print axioms EMClassification.horizon_tube_written_inverse_with_regular_inverse
#print axioms EMClassification.horizon_tube_written_interior_lift_derivative
