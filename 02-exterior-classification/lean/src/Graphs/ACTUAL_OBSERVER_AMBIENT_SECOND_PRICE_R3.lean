import TOD4_GRAPH_ACTUAL_OBSERVER_TENSOR_COORDINATES_R4

/-! The actual ambient Hessian of the observer: no moving-frame
derivatives and a uniform bound quadratic in the two written
input coordinates. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_written_trilinear_bound
    (T : SpaceTimeModel→L[ℝ]ConnectionSlot) (u v w : SpaceTimeModel)
    (A U V W : ℝ) (hA : 0≤A) (hV : 0≤V) (hW : 0≤W)
    (hu : actualGraphWrittenCoordinateBound U u)
    (hv : actualGraphWrittenCoordinateBound V v) (hw : actualGraphWrittenCoordinateBound W w)
    (hT : ∀ i j k,actualGraphWrittenCoordinateBound A (T (eAxis i) (eAxis j) (eAxis k))) :
    actualGraphWrittenCoordinateBound (64*U*V*W*A) (T u v w) := by
  let P : ConnectionSlot→L[ℝ](SpaceTimeModel→L[ℝ]SpaceTimeModel) :=
    ContinuousLinearMap.apply ℝ _ v
  let Q : (SpaceTimeModel→L[ℝ]SpaceTimeModel)→L[ℝ]SpaceTimeModel :=
    ContinuousLinearMap.apply ℝ _ w
  let B := Q.comp (P.comp T)
  have J (i : Ix4) : actualGraphWrittenCoordinateBound (16*V*W*A) (B (eAxis i)) :=
    actualGraph_written_bilinear_bound (T (eAxis i)) v w A V W hA hW hv hw (hT i)
  have H := actualGraph_written_linear_bound B u (16*V*W*A) U (by positivity) hu J
  rw [show 4*U*(16*V*W*A)=64*U*V*W*A by ring] at H
  exact H

theorem actualGraph_observer_ambient_second_price
    (G : Cov2) (V : SpaceTimeModel→SpaceTimeModel) (x u v : SpaceTimeModel)
    (M : MetricConnectionAt G x) (C₀ C₁ C₂ A B U W : ℝ)
    (h₀ : 0≤C₀) (h₁ : 0≤C₁) (h₂ : 0≤C₂) (hA : 0≤A) (hB : 0≤B) (hU : 0≤U) (hW : 0≤W)
    (hV : actualGraphWrittenCoordinateBound C₀ (V x))
    (hV₁ : ∀ i,actualGraphWrittenCoordinateBound C₁ (fderiv ℝ V x (eAxis i)))
    (hV₂ : ∀ i j,actualGraphWrittenCoordinateBound C₂ (fderiv ℝ (fderiv ℝ V) x (eAxis i) (eAxis j)))
    (hΓ : ∀ a i j,|christoffel G x a i j|≤A)
    (hΓ₁ : ∀ a i j k,|chartPartial (fun y=>christoffel G y a i j) x k|≤B)
    (hu : actualGraphWrittenCoordinateBound U u) (hw : actualGraphWrittenCoordinateBound W v) :
    actualGraphWrittenCoordinateBound
      ((16*C₂+64*B*C₀+192*A*C₁+512*A^2*C₀)*U*W)
      (actualGraphAmbientObserverSecond G V x u v) := by
  let D := fderiv ℝ V x
  let Γ := chartGamma G x
  let Z := fderiv ℝ (chartGamma G) x
  have gΓ (i j : Ix4) : actualGraphWrittenCoordinateBound A (Γ (eAxis i) (eAxis j)) := by
    intro d
    rw [show Γ=chartGamma G x from rfl,actualGraph_christoffel_axes]
    exact hΓ d i j
  have gZ (i j k : Ix4) : actualGraphWrittenCoordinateBound B (Z (eAxis i) (eAxis j) (eAxis k)) := by
    intro d
    rw [show Z=fderiv ℝ (chartGamma G) x from rfl,actualGraph_christoffel_derivative_axes G x M]
    exact hΓ₁ d j k i
  have hTwo := actualGraph_written_bilinear_bound (fderiv ℝ (fderiv ℝ V) x) u v C₂ U W h₂ hW hu hw hV₂
  have hMeta := actualGraph_written_trilinear_bound Z u v (V x) B U W C₀ hB hW h₀ hu hw hV gZ
  have hDu := actualGraph_written_linear_bound D u C₁ U h₁ hu hV₁
  have hDv := actualGraph_written_linear_bound D v C₁ W h₁ hw hV₁
  have hU₁ := actualGraph_written_bilinear_bound Γ v (D u) A W (4*U*C₁) hA (by positivity) hw hDu gΓ
  have hU₂ := actualGraph_written_bilinear_bound Γ u (D v) A U (4*W*C₁) hA (by positivity) hu hDv gΓ
  have hNv := actualGraph_written_bilinear_bound Γ v (V x) A W C₀ hA h₀ hw hV gΓ
  have hNuv := actualGraph_written_bilinear_bound Γ u v A U W hA hW hu hw gΓ
  have hU₃ := actualGraph_written_bilinear_bound Γ u (Γ v (V x)) A U (16*W*C₀*A) hA (by positivity) hu hNv gΓ
  have hNeg₁ := actualGraph_written_linear_bound D (Γ u v) C₁ (16*U*W*A) h₁ hNuv hV₁
  have hNeg₂ := actualGraph_written_bilinear_bound Γ (Γ u v) (V x) A (16*U*W*A) C₀ hA h₀ hNuv hV gΓ
  intro d
  change |fderiv ℝ (fderiv ℝ V) x u v d+Z u v (V x) d+Γ v (D u) d+
    Γ u (D v) d+Γ u (Γ v (V x)) d-(D (Γ u v) d+Γ (Γ u v) (V x) d)|≤_
  have h := (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hTwo d) (hMeta d)))
        (hU₁ d))) (hU₂ d))) (hU₃ d)))
    ((abs_add_le _ _).trans (add_le_add (hNeg₁ d) (hNeg₂ d))))
  exact h.trans_eq (by ring)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_written_trilinear_bound
#print axioms EMClassification.Tod4.actualGraph_observer_ambient_second_price