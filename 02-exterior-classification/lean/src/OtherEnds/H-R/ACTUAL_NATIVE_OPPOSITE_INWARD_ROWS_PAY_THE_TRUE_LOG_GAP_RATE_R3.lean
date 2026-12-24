import TOD6_OTHER_END_ACTUAL_TRUE_UNIT_ARC_HAS_COVARIANTLY_ORTHOGONAL_ACCELERATION_R3
import TOD6_OTHER_END_ACTUAL_CORNER_LOG_GAP_SAME_SQUARED_GAP_R3
open Set Filter Function
open scoped Topology Matrix ContDiff BigOperators
namespace EMClassification
noncomputable section

/-- Opposite coorientations rather than a choice of named faces give the
logarithmic gap identity. Differentiation is along the same moving curve;
the small factor |N+M|² appears before division. -/
theorem other_end_actual_two_inward_sheet_rows_pay_the_true_log_gap_rate
    (h : SpatialCov2) (c : ℝ → SpaceModel) (v w : SpaceModel → SpaceModel)
    (t : ℝ) (u : SpaceModel) (K : SpaceModel → ℝ)
    (hc : HasDerivAt c u t)
    (hh : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) (c t))
    (hinv : IsUnit (h (c t)).det)
    (hSym : ∀ᶠ y in 𝓝 (c t), ∀ a b, endMatrixPair (h y) a b=endMatrixPair (h y) b a)
    (hv : DifferentiableAt ℝ v (c t)) (hw : DifferentiableAt ℝ w (c t))
    (hU : ∀ᶠ y in 𝓝 (c t), endMatrixPair (h y) (v y) (v y)=1 ∧ endMatrixPair (h y) (w y) (w y)=1)
    (hV : ∀ z, endMatrixPair (h (c t))
      (fderiv ℝ v (c t) u+normCutIntrinsicGamma h (c t) u (v (c t))) z =
        K z-K (v (c t))*endMatrixPair (h (c t)) (v (c t)) z)
    (hW : ∀ z, endMatrixPair (h (c t))
      (fderiv ℝ w (c t) u+normCutIntrinsicGamma h (c t) u (w (c t))) z =
        -K z+K (w (c t))*endMatrixPair (h (c t)) (w (c t)) z)
    (hP : 0 < endMatrixPair (h (c t)) (v (c t)+w (c t)) (v (c t)+w (c t))) :
    HasDerivAt (fun s => Real.log (Real.sqrt (endMatrixPair (h (c s))
      (v (c s)+w (c s)) (v (c s)+w (c s))))) ((K (w (c t))-K (v (c t)))/2) t := by
  let Q (s : ℝ) := endMatrixPair (h (c s)) (v (c s)+w (c s)) (v (c s)+w (c s))
  let p (s : ℝ) := endMatrixPair (h (c s)) (v (c s)) (w (c s))
  let κ := K (w (c t))-K (v (c t))
  have hQ : Q =ᶠ[𝓝 t] (fun s => 2+(2:ℝ)*p s) := by
    filter_upwards [hc.continuousAt.tendsto.eventually hSym,hc.continuousAt.tendsto.eventually hU] with s hs hh'
    let B := otherEndCutBilinearWritten (h (c s))
    have hRead (a b : SpaceModel) : B a b=endMatrixPair (h (c s)) a b := other_end_actual_cut_bilinear_written_reads_matrix _ _ _
    have e₁ : B (v (c s)) (v (c s))=1 := (hRead _ _).trans hh'.1
    have e₂ : B (w (c s)) (w (c s))=1 := (hRead _ _).trans hh'.2
    have e₃ : B (w (c s)) (v (c s))=B (v (c s)) (w (c s)) :=
      (hRead _ _).trans ((hs _ _).trans (hRead _ _).symm)
    change endMatrixPair _ _ _ = 2+2*endMatrixPair _ _ _
    rw [←hRead,←hRead]
    simp only [map_add,_root_.add_apply,e₁,e₂,e₃]
    ring
  have hU' := hv.hasFDerivAt.comp_hasDerivAt t hc
  have hW' := hw.hasFDerivAt.comp_hasDerivAt t hc
  have hCross := other_end_actual_true_curve_native_covariant_product_rule h c (v ∘ c) (w ∘ c) t u
    (fderiv ℝ v (c t) u) (fderiv ℝ w (c t) u) hc hU' hW' hh hinv hSym
  simp only [Function.comp_apply] at hCross
  rw [hV (w (c t)),hSym.self_of_nhds (v (c t)) (_+_),hW (v (c t)),
    hSym.self_of_nhds (w (c t)) (v (c t))] at hCross
  have hMul : HasDerivAt (fun s => 2+(2:ℝ)*p s)
      (2*((K (w (c t))-K (v (c t))*p t)+(-K (v (c t))+K (w (c t))*p t))) t :=
    (hCross.const_mul 2).const_add 2
  have hRate : HasDerivAt Q (Q t*κ) t := by
    have he : 2*((K (w (c t))-K (v (c t))*p t)+(-K (v (c t))+K (w (c t))*p t))=Q t*κ := by
      rw [hQ.self_of_nhds]; dsimp only [κ]; ring
    rw [he] at hMul
    exact hMul.congr_of_eventuallyEq hQ
  have hPos : ∀ᶠ s in 𝓝 t, 0 < Q s := hRate.continuousAt (Ioi_mem_nhds hP)
  have hSq : (fun s => (Real.sqrt (Q s))^2) =ᶠ[𝓝 t] Q :=
    hPos.mono fun s hs => Real.sq_sqrt hs.le
  apply other_end_actual_corner_log_gap_from_same_squared_gap (fun s => Real.sqrt (Q s)) t κ (Real.sqrt_pos.mpr hP)
  rw [Real.sq_sqrt hP.le]
  exact hRate.congr_of_eventuallyEq hSq

end
end EMClassification
#print axioms EMClassification.other_end_actual_two_inward_sheet_rows_pay_the_true_log_gap_rate
