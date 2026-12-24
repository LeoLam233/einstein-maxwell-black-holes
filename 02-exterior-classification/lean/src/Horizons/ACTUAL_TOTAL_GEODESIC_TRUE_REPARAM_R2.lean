import TOD6_HORIZON_ACTUAL_FULL_HESSIAN_COMP_CHAIN_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Total geodesicity of an actual ordinary sheet survives a true
ambient connection change and the induced same-dimensional change of
height parameter. The extra second derivative of the base change is
tangent, not silently set to zero. -/
theorem horizon_actual_total_geodesic_new_chart_and_parameter
    (G G' : Cov2) (X Y : E → SpaceTimeModel) (R : SpaceTimeModel → SpaceTimeModel)
    (k : E → E) (x : E)
    (U : Set E) (hU : IsOpen U) (hx : x ∈ U) (hXY : EqOn (R ∘ X) (Y ∘ k) U)
    (hX : ContDiffAt ℝ (1+1) X x) (hY : ContDiffAt ℝ (1+1) Y (k x))
    (hR : ContDiffAt ℝ (1+1) R (X x)) (hk : ContDiffAt ℝ (1+1) k x)
    (hIJ : Injective (fderiv ℝ R (X x))) (hIX : Injective (fderiv ℝ X x))
    (hConn : ConnectionMap G G' R (X x))
    (hChainX : ∀ᶠ y in 𝓝 x, fderiv ℝ (R ∘ X) y =
      (fderiv ℝ R (X y)).comp (fderiv ℝ X y))
    (hChainY : ∀ᶠ y in 𝓝 x, fderiv ℝ (Y ∘ k) y =
      (fderiv ℝ Y (k y)).comp (fderiv ℝ k y))
    (hOld : ∀ u v : E, ∃ w : E, fderiv ℝ Y (k x) w = immersionSecond G' Y (k x) u v) :
    ∀ u v : E, ∃ w : E, fderiv ℝ X x w = immersionSecond G X x u v := by
  let J := fderiv ℝ R (X x)
  let A := fderiv ℝ X x
  let B := fderiv ℝ Y (k x)
  let C := fderiv ℝ k x
  have hBase : R (X x) = Y (k x) := hXY hx
  have hFirstGerm : fderiv ℝ (R ∘ X) =ᶠ[𝓝 x] fderiv ℝ (Y ∘ k) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have he : (R ∘ X) =ᶠ[𝓝 y] (Y ∘ k) := Filter.mem_of_superset (hU.mem_nhds hy) hXY
    exact he.fderiv_eq
  have hFirst : J.comp A = B.comp C :=
    hChainX.self_of_nhds.symm.trans (hFirstGerm.eq_of_nhds.trans hChainY.self_of_nhds)
  have hh (v : E) : J (A v) = B (C v) :=
    congrArg (fun L : E →L[ℝ] SpaceTimeModel => L v) hFirst
  have hSurj : Surjective C := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=C.toLinearMap) rfl).mp
    intro u v h
    exact hIX (hIJ ((hh u).trans ((congrArg B h).trans (hh v).symm)))
  intro u v
  have hSecond := congrArg (fun L : E →L[ℝ] E →L[ℝ] SpaceTimeModel => L u v)
    hFirstGerm.fderiv_eq
  rw [horizon_actual_full_hessian_comp_chain R X x u v hR hX hChainX,
    horizon_actual_full_hessian_comp_chain Y k x u v hY hk hChainY] at hSecond
  have he₁ : J (immersionSecond G X x u v) =
      immersionSecond G' Y (k x) (C u) (C v) + B (fderiv ℝ (fderiv ℝ k) x u v) := by
    have hC := hConn (A u) (A v)
    change fderiv ℝ (fderiv ℝ R) (X x) (A u) (A v) +
      chartGamma G' (R (X x)) (J (A u)) (J (A v)) = J (chartGamma G (X x) (A u) (A v)) at hC
    rw [hBase,hh,hh] at hC
    change fderiv ℝ (fderiv ℝ R) (X x) (A u) (A v) + J (fderiv ℝ (fderiv ℝ X) x u v) =
      fderiv ℝ (fderiv ℝ Y) (k x) (C u) (C v) + B (fderiv ℝ (fderiv ℝ k) x u v) at hSecond
    rw [immersionSecond_apply,immersionSecond_apply,map_add]
    change J (fderiv ℝ (fderiv ℝ X) x u v) + J (chartGamma G (X x) (A u) (A v)) =
      fderiv ℝ (fderiv ℝ Y) (k x) (C u) (C v) +
        chartGamma G' (Y (k x)) (B (C u)) (B (C v)) + B (fderiv ℝ (fderiv ℝ k) x u v)
    rw [←hC]
    calc
      _ = (fderiv ℝ (fderiv ℝ R) (X x) (A u) (A v) +
          J (fderiv ℝ (fderiv ℝ X) x u v)) +
            chartGamma G' (Y (k x)) (B (C u)) (B (C v)) := by abel
      _ = _ := by rw [hSecond]; abel
  obtain ⟨s,hs⟩ := hOld (C u) (C v)
  obtain ⟨w,hw⟩ := hSurj (s+fderiv ℝ (fderiv ℝ k) x u v)
  refine ⟨w,hIJ ?_⟩
  change J (A w) = J (immersionSecond G X x u v)
  rw [hh,hw,map_add,he₁]
  change B s = immersionSecond G' Y (k x) (C u) (C v) at hs
  rw [hs]

end
end EMClassification
#print axioms EMClassification.horizon_actual_total_geodesic_new_chart_and_parameter
