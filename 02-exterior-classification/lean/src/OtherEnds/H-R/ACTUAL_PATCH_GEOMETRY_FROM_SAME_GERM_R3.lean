import TOD6_OTHER_END_ACTUAL_SIGNED_GERM_NULL_TIME_DERIV_R3

import TOD6_OTHER_END_ACTUAL_MARKED_PATCH_FROM_HEIGHT_JETS_R5
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {o : H.outside}

/-- A signed local stationary slice germ, read by the two actual
adjacent charts, yields the complete marked crossing geometry.
All zeros encountered in the retained windows are actual stationary
translates of points in the original minimizing cut K. -/
theorem other_end_actual_patch_geometry_from_same_signed_physical_germ
    {a q b : actualPathClassCover o} (L : H.NormalLeg o a q) (R : H.NormalLeg o q b)
    (K : Set H.outside) (f : M → ℝ) (hf : Continuous f)
    (ρ : SpaceTimeModel → ℝ)
    (hρ : DifferentiableAt ℝ ρ (extChartAt STModel (H.coverPoint o q) (H.coverPoint o q)))
    (h0 : ρ (extChartAt STModel (H.coverPoint o q) (H.coverPoint o q)) = 0)
    (hEq : f =ᶠ[𝓝 (H.coverPoint o q)] ρ ∘ extChartAt STModel (H.coverPoint o q))
    (hZ : ∀ᶠ p in 𝓝 (H.coverPoint o q), f p = 0 → ∃ z ∈ K, ∃ s : ℝ, p = H.flow.eval s z.val)
    (hL : 0 < fderiv ℝ ρ (extChartAt STModel (H.coverPoint o q) (H.coverPoint o q)) L.k1)
    (hR : 0 < fderiv ℝ ρ (extChartAt STModel (H.coverPoint o q) (H.coverPoint o q)) R.k0) :
    let P : Set (actualPathClassCover o) :=
      {y | ∃ z ∈ K, ∃ s : ℝ, H.coverPoint o y = H.flow.eval s z.val}
    Nonempty (OtherEndMarkedPatchGeometry L R P) := by
  let p := H.coverPoint o q
  let P : Set (actualPathClassCover o) :=
    {y | ∃ z ∈ K, ∃ s : ℝ, H.coverPoint o y = H.flow.eval s z.val}
  let h := f ∘ H.coverPoint o
  have hC : Continuous h := hf.comp (H.coverPoint_continuous o)
  have hOne : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hZero : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hP₁ : L.physical 1 = p := (L.physical_eq hOne).trans (congrArg (H.coverPoint o) L.lifted_one)
  have hP₀ : R.physical 0 = p := (R.physical_eq hZero).trans (congrArg (H.coverPoint o) R.lifted_zero)
  have hPosL := L.other_end_actual_signed_germ_reads_same_null_time_jet 1 hOne f ρ
    (hP₁.symm ▸ hρ) (hP₁.symm ▸ hEq)
  have hPosR := R.other_end_actual_signed_germ_reads_same_null_time_jet 0 hZero f ρ
    (hP₀.symm ▸ hρ) (hP₀.symm ▸ hEq)
  rw [hP₁,L.velocity_one] at hPosL
  rw [hP₀,R.velocity_zero] at hPosR
  have hOL : L.path 1 ∈ L.D.O := (L.arc_true 1 hOne).1
  have hUR : R.path 0 ∈ R.D.O := (R.arc_true 0 hZero).1
  have hLimL : Tendsto (H.coverPoint o ∘ L.D.lift) (𝓝 (L.path 1)) (𝓝 p) := by
    have hl := (H.coverPoint_continuous o).continuousAt.comp
      (L.D.cont.continuousAt (L.D.openO.mem_nhds hOL))
    simpa only [Function.comp_apply,show L.D.lift (L.path 1) = q from L.lifted_one] using hl.tendsto
  have hLimR : Tendsto (H.coverPoint o ∘ R.D.lift) (𝓝 (R.path 0)) (𝓝 p) := by
    have hr := (H.coverPoint_continuous o).continuousAt.comp
      (R.D.cont.continuousAt (R.D.openO.mem_nhds hUR))
    simpa only [Function.comp_apply,show R.D.lift (R.path 0) = q from R.lifted_zero] using hr.tendsto
  have hEL : ∀ᶠ z in 𝓝 (L.path 1), h (L.D.lift z) = 0 → L.D.lift z ∈ P := hLimL.eventually hZ
  have hER : ∀ᶠ z in 𝓝 (R.path 0), h (R.D.lift z) = 0 → R.D.lift z ∈ P := hLimR.eventually hZ
  obtain ⟨O,hOP,hO,hOm⟩ := mem_nhds_iff.mp hEL
  obtain ⟨U,hUP,hU,hUm⟩ := mem_nhds_iff.mp hER
  have hz : h q = 0 := hEq.self_of_nhds.trans h0
  exact other_end_actual_patch_geometry_from_two_physical_height_jets L R P h hC hz
    O U hO hU hOm hUm (fun _ hz => hOP hz) (fun _ hz => hUP hz) _ _ hL hR hPosL hPosR

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_patch_geometry_from_same_signed_physical_germ