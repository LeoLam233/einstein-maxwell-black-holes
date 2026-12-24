import TOD6_OTHER_END_ACTUAL_WRITTEN_METRIC_LINE_THREE_TERMS_R4
open Set Filter Function
open scoped Topology BigOperators ContDiff Matrix
namespace EMClassification
noncomputable section

/-- The physical scalar metric-line identity differentiates the
original unit-normal constraint, without requiring the spatial matrix
to take values in a nested operator-norm presentation. -/
theorem other_end_actual_written_unit_derivative_from_native_slots
    (h : SpatialCov2) (v : SpaceModel → SpaceModel) (x w : SpaceModel)
    (hh : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) x)
    (hv : DifferentiableAt ℝ v x)
    (hUnit : ∀ᶠ y in 𝓝 x, endMatrixPair (h y) (v y) (v y) = 1)
    (hSym : ∀ a b, endMatrixPair (h x) a b = endMatrixPair (h x) b a) :
    let dh : Matrix Ix3 Ix3 ℝ := fun i j => fderiv ℝ (fun y => h y i j) x w
    endMatrixPair (h x) (fderiv ℝ v x w) (v x) =
      -(endMatrixPair dh (v x) (v x))/2 := by
  intro dh
  let r := normCutLine x w
  have h0 : normCutLine x w 0 = x := by simp [normCutLine]
  have hR : Tendsto r (𝓝 0) (𝓝 x) := by
    simpa only [r,h0] using (normCutLine_jet x w).continuousAt.tendsto
  have hA := other_end_actual_written_metric_line_all_three_typed_terms h v v x w hh hv hv
  have hE : (fun t => endMatrixPair (h (r t)) (v (r t)) (v (r t))) =ᶠ[𝓝 (0:ℝ)]
      (fun _ => (1:ℝ)) := hR.eventually hUnit
  have he := hA.deriv.symm.trans hE.deriv_eq
  change _ = deriv (fun _ : ℝ => (1:ℝ)) 0 at he
  rw [deriv_const, hSym (v x) (fderiv ℝ v x w)] at he
  linarith only [he]

/-- Differentiate the actual normalized conormal on a single affine
line: metric derivative, normal derivative and normalization
derivative are all taken from the same physical fields. -/
theorem other_end_actual_written_row_derivative_from_native_slots
    (h : SpatialCov2) (v : SpaceModel → SpaceModel) (s f : SpaceModel → ℝ)
    (x w u : SpaceModel)
    (hh : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) x)
    (hv : DifferentiableAt ℝ v x) (hs : DifferentiableAt ℝ s x)
    (hf : ContDiffAt ℝ (1+1) f x)
    (hRow : ∀ᶠ y in 𝓝 x, fderiv ℝ f y u = s y * endMatrixPair (h y) (v y) u) :
    let dh : Matrix Ix3 Ix3 ℝ := fun i j => fderiv ℝ (fun y => h y i j) x w
    fderiv ℝ (fderiv ℝ f) x w u =
       fderiv ℝ s x w * endMatrixPair (h x) (v x) u +
       s x * (endMatrixPair dh (v x) u + endMatrixPair (h x) (fderiv ℝ v x w) u) := by
  intro dh
  let r := normCutLine x w
  have h0 : normCutLine x w 0 = x := by simp [normCutLine]
  have hR : Tendsto r (𝓝 0) (𝓝 x) := by
    simpa only [r,h0] using (normCutLine_jet x w).continuousAt.tendsto
  have hVc : DifferentiableAt ℝ (fun _ : SpaceModel => u) x := differentiableAt_const u
  have hA := other_end_actual_written_metric_line_all_three_typed_terms h v (fun _ => u) x w hh hv hVc
  have hz : endMatrixPair (h x) (v x) 0 = 0 := by simp [endMatrixPair]
  have hZ : fderiv ℝ (fun _ : SpaceModel => u) x = 0 := by simp
  have hA' : HasDerivAt (fun t => endMatrixPair (h (r t)) (v (r t)) u)
      (endMatrixPair dh (v x) u + endMatrixPair (h x) (fderiv ℝ v x w) u) 0 := by
    simpa only [dh,r,hZ,zero_apply,hz,add_zero] using hA
  have hS : HasDerivAt (s ∘ r) (fderiv ℝ s x w) 0 := norm_cut_line_derivative s (x:=x) (A:=w) hs
  have hProduct := hS.mul hA'
  have hD := (hf.fderiv_right (m:=1) (by decide)).differentiableAt (by simp)
  have hCot := (norm_cut_line_derivative (fderiv ℝ f) (x:=x) (A:=w) hD).clm_apply
    (hasDerivAt_const (0:ℝ) u)
  have hE : (fun t => fderiv ℝ f (r t) u) =ᶠ[𝓝 (0:ℝ)]
      (fun t => s (r t) * endMatrixPair (h (r t)) (v (r t)) u) := hR.eventually hRow
  have hLeft : deriv (fun t => fderiv ℝ f (r t) u) 0 = fderiv ℝ (fderiv ℝ f) x w u := by
    simpa [r] using hCot.deriv
  rw [←hLeft,hE.deriv_eq]
  have hEq : ((s ∘ r) * (fun t => endMatrixPair (h (r t)) (v (r t)) u)) =
      (fun t => s (r t) * endMatrixPair (h (r t)) (v (r t)) u) := rfl
  have hr0 : r 0 = x := h0
  rw [hEq] at hProduct
  simpa only [Function.comp_apply,hr0,add_comm] using hProduct.deriv

end
end EMClassification
#print axioms EMClassification.other_end_actual_written_unit_derivative_from_native_slots
#print axioms EMClassification.other_end_actual_written_row_derivative_from_native_slots
