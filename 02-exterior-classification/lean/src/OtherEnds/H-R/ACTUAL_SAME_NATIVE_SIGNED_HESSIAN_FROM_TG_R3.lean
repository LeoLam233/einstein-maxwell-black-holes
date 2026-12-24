import TOD2_ANY_END_KID_20_R3
import TOD6_OTHER_END_ACTUAL_SAME_CUT_COVARIANT_SIGNED_HESSIAN_K_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Apply the scalar covariant Gauss law inside the literal original
AF cut chart. Uses its own marked metric, Christoffel, and K. -/
theorem OriginalKIDEndContext.other_end_actual_same_native_signed_hessian_from_TG
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.R, ∀ x : SpaceModel, R < ‖x‖ → ∀ (f : SpaceTimeModel → ℝ) (w u : SpaceModel),
      let p := Q.selectedEnd.ι x
      let G := coordTensor Q.raw.g p
      let j := Q.endMap p
      let z := j x
      let Γ := chartGamma G z (fderiv ℝ j x w) (fderiv ℝ j x u)
      let n := Q.normOriginalEndNormalWritten p x
      let γ := normCutIntrinsicGamma Q.endMetric x w u
      ContDiffAt ℝ (1+1) f z →
      fderiv ℝ (fderiv ℝ f) z (fderiv ℝ j x w) (fderiv ℝ j x u) = fderiv ℝ f z Γ →
      fderiv ℝ (fderiv ℝ (f ∘ j)) x w u - fderiv ℝ (f ∘ j) x γ =
        endMatrixPair (Q.endSecond x) w u * fderiv ℝ f z n := by
  obtain ⟨R,hR,hSup⟩ := Q.norm_original_far_selected_chart_supply
  have hCo : Q.R ≤ R := (le_max_left _ _).trans hR
  refine ⟨R,hCo,?_⟩
  intro x hx f w u p G j z Γ n γ hf hTG
  obtain ⟨hO,hxo,_,hdom,hInv,_⟩ := hSup x hx
  have hQ : Q.R < ‖x‖ := hCo.trans_lt hx
  have hSrc := hdom x hxo
  have hNInv : ∀ᶠ y in 𝓝 x, IsUnit (Q.endMetric y).det :=
    Filter.Eventually.mono (hO.mem_nhds hxo) (fun y hy => hInv y hy)
  have hSplit := (Q.norm_true_initial_cut_shape_on_germ p hQ hSrc hNInv).1.self_of_nhds w u
  change fderiv ℝ (fderiv ℝ j) x w u+Γ =
    fderiv ℝ j x γ+endMatrixPair (Q.endSecond x) w u • n at hSplit
  exact other_end_actual_same_cut_covariant_signed_hessian_reads_K
    j f x w u γ Γ n (endMatrixPair (Q.endSecond x) w u)
    (Q.endMap_smooth p hQ hSrc) hf hSplit hTG

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_same_native_signed_hessian_from_TG