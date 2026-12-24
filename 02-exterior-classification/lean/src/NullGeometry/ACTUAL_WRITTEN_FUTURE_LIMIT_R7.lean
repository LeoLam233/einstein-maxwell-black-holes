import TOD6_ACTUAL_WRITTEN_BILINEAR_EVAL_LIMIT
import DOC_ACTUAL_NULL_ENERGY_CORE_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The strict future cone is retained by a true returning
phase limit with fixed negative metric energy. The expression
uses the same actual time orientation in every returning chart. -/
theorem actual_writtenFuture_timelike_limit (p : M)
    {z w : ℕ → SpaceTimeModel} {z₀ w₀ : SpaceTimeModel}
    (hz₀ : z₀ ∈ (extChartAt STModel p).target)
    (hz : Tendsto z atTop (𝓝 z₀)) (hw : Tendsto w atTop (𝓝 w₀))
    {a : ℝ} (ha : a < 0)
    (hE : ∀ᶠ n in atTop, chartB (coordTensor H.g p) (z n) (w n) (w n) = a)
    (hF : let e := extChartAt STModel p
      ∀ᶠ n in atTop, chartB (coordTensor H.g p) (z n) (w n)
        (chartForward p (e.symm (z n)) (H.timeDirection (e.symm (z n)))) < 0) :
    let e := extChartAt STModel p
    FutureTimelike H.g H.timeDirection (e.symm z₀)
      (mfderiv STModel STModel e.symm z₀ w₀) := by
  let e := extChartAt STModel p
  let x := e.symm z₀
  let A := mfderiv STModel STModel e.symm z₀
  let B := chartB (coordTensor H.g p)
  let T := fun y => chartForward p (e.symm y) (H.timeDirection (e.symm y))
  have hT : Tendsto (fun n => T (z n)) atTop (𝓝 (T z₀)) :=
    ((H.direction_continuous p).continuousAt ((isOpen_extChartAt_target p).mem_nhds hz₀)).tendsto.comp hz
  have hx : x ∈ e.source := e.map_target hz₀
  have hBack : A (T z₀) = H.timeDirection x := by
    have he : e x = z₀ := e.right_inv hz₀
    change mfderiv STModel STModel e.symm z₀ (chartForward p x (H.timeDirection x)) = _
    rw [← he]
    exact chartBackward_forward p x hx _
  have hNo (hneg : B z₀ w₀ w₀ < 0) : B z₀ w₀ (T z₀) ≠ 0 := by
    intro h0
    have h1 : H.g x (A w₀) (A w₀) < 0 := by simpa only [B,chartB_physical] using hneg
    have hp : H.g x (A w₀) (H.timeDirection x) = 0 := by
      rw [← hBack]
      exact (chartB_physical H.g p z₀ w₀ (T z₀)).symm.trans h0
    have hn : A w₀ ≠ 0 := by
      intro h
      have hzB : H.g x (0 : TVec x) (0 : TVec x) = 0 := by simp
      rw [h,hzB] at h1
      exact (lt_irrefl _) h1
    exact not_lt_of_ge (actualLorentz_causalPerp_nonnegative H.g H.lorentz x (A w₀)
      (H.timeDirection x) hn h1.le hp) (H.timelike_direction x)
  have hPair := H.actualWritten_chartB_eval_tendsto p hz₀ hz hw hw
  have hO := H.actualWritten_chartB_eval_tendsto p hz₀ hz hw hT
  have hVal : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  have hEn : B z₀ w₀ w₀ = a :=
    tendsto_nhds_unique hPair (hVal.congr' (hE.mono fun _ hn => hn.symm))
  have hNonpos : B z₀ w₀ (T z₀) ≤ 0 :=
    le_of_tendsto_of_tendsto hO tendsto_const_nhds (hF.mono fun _ h => h.le)
  have hOri := lt_of_le_of_ne hNonpos (hNo (hEn.symm ▸ ha))
  change H.g x (A w₀) (A w₀) < 0 ∧ H.g x (A w₀) (H.timeDirection x) < 0
  rw [← hBack,← chartB_physical H.g p z₀ w₀ (T z₀),← chartB_physical H.g p z₀ w₀ w₀]
  exact ⟨hEn.symm ▸ ha,hOri⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_writtenFuture_timelike_limit
