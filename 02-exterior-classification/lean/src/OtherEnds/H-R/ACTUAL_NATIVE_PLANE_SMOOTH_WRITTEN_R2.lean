import TOD6_OTHER_END_ACTUAL_ARBITRARY_END_METRIC_ALL_SLOTS_R6
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The written parametrization of a far Cartesian plane on an
arbitrary actual marked end inherits the same smooth inclusion and
the precise cut tangent derivative; no timelikeness on that end. -/
theorem ClassificationInput.other_end_actual_native_marked_plane_smooth_written
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x : SpaceModel) (hx : E.R₀ < ‖x‖) (P : SpaceModel →L[ℝ] ℝ) :
    let J := (extChartAt STModel (E.ι x)) ∘ E.ι
    let c := fun w : P.ker => J (x+w.val)
    ContDiffAt ℝ ∞ c 0 ∧
      c 0 = extChartAt STModel (E.ι x) (E.ι x) ∧
      ∀ w : P.ker, fderiv ℝ c 0 w = fderiv ℝ J x w.val := by
  let J := (extChartAt STModel (E.ι x)) ∘ E.ι
  let A := fun w : P.ker => x+w.val
  have hU : IsOpen {x : SpaceModel | E.R₀ < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hC := (contMDiffAt_iff.mp (E.smooth.contMDiffAt (hU.mem_nhds hx))).2
  have hRange : range CutModel = (univ : Set SpaceModel) := by simp [CutModel]
  rw [hRange,contDiffWithinAt_univ] at hC
  have hJ : ContDiffAt ℝ ∞ J x := by
    exact hC
  have hA₀ : A 0 = x := by simp [A]
  let L : P.ker →L[ℝ] SpaceModel := P.ker.subtypeL
  have hAc : ContDiffAt ℝ ∞ A 0 := contDiffAt_const.add L.contDiff.contDiffAt
  have hAd : HasFDerivAt A L 0 := L.hasFDerivAt.const_add x
  have hJd : HasFDerivAt J (fderiv ℝ J x) (A 0) := hA₀.symm ▸
    (hJ.differentiableAt (by simp)).hasFDerivAt
  refine ⟨(hA₀.symm ▸ hJ).comp _ hAc,?_ ,?_⟩
  · change J (A 0) = extChartAt STModel (E.ι x) (E.ι x)
    rw [hA₀]
    rfl
  · intro w
    change fderiv ℝ (J ∘ A) 0 w = _
    rw [(hJd.comp 0 hAd).fderiv]
    rfl

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_marked_plane_smooth_written