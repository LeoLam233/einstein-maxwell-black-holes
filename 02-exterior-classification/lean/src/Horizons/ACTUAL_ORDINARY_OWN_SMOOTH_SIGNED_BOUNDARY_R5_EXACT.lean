import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT
import TOD6_HORIZON_ACTUAL_CORNER_WRITTEN_SIGNED_HEIGHT_CONORMALS_EXACT_R4
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

/-- A smooth ordinary horizon gives its actual signed upper
inequality in the original ambient coordinates and with the exact
continued conormal. There is only one active constraint here. -/
theorem actual_ordinary_own_smooth_horizon_signed_boundary_with_exact_height
    (D : H.ActualHorizonGraphBox p V) (hD : D.OriginalSmoothPhysicalHorizon) :
    let z := extChartAt STModel p p
    let L := (fluxBoxFrame 1 (by norm_num)).trans D.L
    ∃ f : SpaceTimeModel → ℝ,
      (∀ q, f q = D.b (L.symm (q-z)).2-(L.symm (q-z)).1) ∧ f z = 0 ∧ ContDiffAt ℝ ∞ f z ∧
      fderiv ℝ f z = -originalCornerAmbientConormal L (fderiv ℝ D.b 0) ∧
      (∀ᶠ q in 𝓝 p, q ∈ H.outside ↔ 0 < f (extChartAt STModel p q)) := by
  intro z L
  let J := fun w : SpaceTimeModel => L.symm (w-z)
  let f := fun w => D.b (J w).2-(J w).1
  have h0 : J z = 0 := by simp [J]
  obtain ⟨r,hr,hb,_⟩ := hD
  have hb0 := hb.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hJ : ContDiff ℝ ∞ J := L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hf : ContDiffAt ℝ ∞ f z := by
    have hb' : ContDiffAt ℝ ∞ D.b (J z).2 := by simpa only [h0,Prod.snd_zero] using hb0
    exact (hb'.comp z hJ.snd.contDiffAt).sub hJ.fst.contDiffAt
  have hf' := (original_corner_written_height_inequalities_exact_ambient_conormals L z z D.b
    (by simpa only [J,h0,Prod.snd_zero] using hb0.differentiableAt (by simp))).2.fderiv
  refine ⟨f,fun _ => rfl,by simp [f,h0,D.center],hf,?_,?_⟩
  · simpa only [f,J,h0,Prod.snd_zero] using hf'
  · let e := extChartAt STModel p
    have hp : p ∈ e.source := mem_extChartAt_source p
    have hA : ContinuousAt (fun q : M => J (e q)) p :=
      hJ.continuous.continuousAt.comp ((continuousOn_extChartAt p).continuousAt (isOpen_extChartAt_source p |>.mem_nhds hp))
    have hT : Tendsto (fun q : M => J (e q)) (𝓝 p) (𝓝 (0,0)) := by
      have h := hA.tendsto
      change Tendsto (fun q : M => J (e q)) (𝓝 p) (𝓝 (J z)) at h
      rw [h0] at h
      exact h
    filter_upwards [hT.eventually D.outsideGerm,(isOpen_extChartAt_source p).mem_nhds hp] with q hq hSource
    have hRead : e.symm (z + D.L (fluxBoxFrame 1 (by norm_num) (J (e q)))) = q := by
      change e.symm (z+L (J (e q))) = q
      rw [show L (J (e q)) = e q-z by exact L.apply_symm_apply _,
        show z + (e q-z) = e q by abel,e.left_inv hSource]
    rw [hRead] at hq
    exact hq.trans (by change _ ↔ 0 < D.b _ - _; rw [sub_pos])

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actual_ordinary_own_smooth_horizon_signed_boundary_with_exact_height