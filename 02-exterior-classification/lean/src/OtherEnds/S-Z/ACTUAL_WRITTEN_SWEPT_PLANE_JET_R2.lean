import DOC_ACTUAL_FLOWBOX_SMOOTH_FORWARD
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S E : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Write the stationary sweep of an arbitrary actual two-dimensional
native cut in the very same original spacetime chart. The true
differential is stationary generator plus the original cut differential. -/
theorem ClassificationInput.other_end_actual_written_swept_plane_jet
    (H : ClassificationInput (M:=M) (S:=S)) (p : H.outside)
    (c : E → SpaceTimeModel) (q : E) (hc : ContDiffAt ℝ ∞ c q)
    (h0 : c q = extChartAt STModel p.val p.val) :
    let Q := fun z : ℝ × E => H.actualFlowboxWritten p (z.1,c z.2)
    ContDiffAt ℝ ∞ Q (0,q) ∧
      ∀ z : ℝ × E, fderiv ℝ Q (0,q) z =
        z.1 • H.actualFlowboxChartVelocity p + fderiv ℝ c q z.2 := by
  let e := extChartAt STModel p.val
  let z := e p.val
  let Ψ := fun a : ℝ × SpaceTimeModel => H.flow.eval a.1 (e.symm a.2)
  let A : Set (ℝ × SpaceTimeModel) := univ ×ˢ e.target
  let U := A ∩ Ψ ⁻¹' e.source
  have hSrc : p.val ∈ e.source := mem_extChartAt_source p.val
  have hZ : z ∈ e.target := e.map_source hSrc
  have hA : IsOpen A := isOpen_univ.prod (isOpen_extChartAt_target p.val)
  have hΨ : ContinuousOn Ψ A := H.flow_smooth.continuous.comp_continuousOn
    (continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt_symm p.val).comp continuous_snd.continuousOn (fun _ ha => ha.2)))
  have hU : IsOpen U := hΨ.isOpen_inter_preimage hA (isOpen_extChartAt_source p.val)
  have hz : ((0:ℝ),z) ∈ U := by
    refine ⟨⟨mem_univ _,hZ⟩,?_⟩
    change H.flow.eval 0 (e.symm z) ∈ e.source
    rwa [H.flow.zero,e.left_inv hSrc]
  have hG : ContDiffAt ℝ ∞ (H.actualFlowboxWritten p) (0,z) := by
    apply ContDiffOn.contDiffAt _ (hU.mem_nhds hz)
    exact stationary_written_joint_contDiffOn_top H.flow H.flow_smooth p.val p.val U
            (fun _ ha => ha.1.2) (fun a ha => by
        have hr := ha.2
        change H.flow.eval a.1 (e.symm a.2) ∈ e.source at hr
        simpa only [e,extChartAt_source] using hr)
  let J := fun z : ℝ × E => (z.1,c z.2)
  have hJ : ContDiffAt ℝ ∞ J (0,q) :=
    contDiffAt_fst.prodMk (hc.comp _ contDiffAt_snd)
  have hJ₀ : J (0,q) = (0,z) := Prod.ext rfl h0
  have hJd : HasFDerivAt J ((ContinuousLinearMap.fst ℝ ℝ E).prod
      ((fderiv ℝ c q).comp (ContinuousLinearMap.snd ℝ ℝ E))) (0,q) :=
    (hasFDerivAt_fst (p:=(0,q))).prodMk
      ((hc.differentiableAt (by simp)).hasFDerivAt.comp (0,q) (hasFDerivAt_snd (p:=(0,q))))
  have hGd := (H.actualFlowboxWritten_hasFDerivAt p).2.1
  change HasFDerivAt (H.actualFlowboxWritten p) (fderiv ℝ (H.actualFlowboxWritten p) (0,z)) (0,z) at hGd
  have hJet := ((hJ₀.symm ▸ hGd).comp (0,q) hJd).fderiv
  refine ⟨(hJ₀.symm ▸ hG).comp _ hJ,fun w => ?_⟩
  change fderiv ℝ (H.actualFlowboxWritten p ∘ J) (0,q) w = _
  rw [hJet,hJ₀,ContinuousLinearMap.comp_apply]
  exact (H.actualFlowboxWritten_hasFDerivAt p).2.2 _ _

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_written_swept_plane_jet