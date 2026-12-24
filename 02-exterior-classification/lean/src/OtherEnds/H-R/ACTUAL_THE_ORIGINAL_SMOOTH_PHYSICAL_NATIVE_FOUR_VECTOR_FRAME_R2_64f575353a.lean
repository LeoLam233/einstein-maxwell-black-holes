import TOD6_OTHER_END_ACTUAL_THE_TRUE_DOUBLE_PHYSICAL_EXPONENTIAL_AT_A_COMMON_ZERO_LAUNCH_HAS_THE_ACTUAL_SUM_OF_THE_THREE_INPUT_JETS
import TOD6_HORIZON_GENERATOR_CANONICAL_TUBE_CENTRAL_JET_INVERSE_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_WRITTEN_INVERSE_ATLAS_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Construct the physical local inverse on the central generator, using the
*same* ordinary input frame and actual double exponential. The null-screen
Gram identities replace any supplied determinant or inverse. In particular
its inverse room is one to which the true labelled S₀-seed theorem applies. -/
theorem ClassificationInput.other_end_actual_true_original_two_launch_tube_has_an_inverse_at_each_genuine_smooth_null_frame
    (H:ClassificationInput (M:=M) (S:=S)) (γ:ℝ→M) (E₁ E₂:ℝ→SpaceTimeModel)
    (N:ℝ→(ℝ×ℝ)→SpaceTimeModel) (s:ℝ) (k:TVec (γ s)) (hc:ContinuousAt γ s)
    (hs:LightScreen (H.g (γ s)) k (E₁ s) (E₂ s)) (hk:H.g (γ s) k k=0)
    (h₁:H.g (γ s) k (N s 0)=1) (h₂:H.g (γ s) (E₁ s) (N s 0)=0) (h₃:H.g (γ s) (E₂ s) (N s 0)=0) :
    let p := γ s
    let e := extChartAt STModel p
    let x : OriginalGeneratorTubeParameters := (s,(0,0))
    let F := fun z:OriginalGeneratorTubeParameters => e (γ z.1)
    let W₁ := fun z:OriginalGeneratorTubeParameters => chartForward p (γ z.1) (E₁ z.1)
    let W₂ := fun z:OriginalGeneratorTubeParameters => chartForward p (γ z.1) (E₂ z.1)
    let W₃ := fun z:OriginalGeneratorTubeParameters =>
      chartForward p (H.horizonOriginalCentralPhysicalDisk γ E₁ E₂ z.1 z.2.1) (N z.1 z.2.1)
    ContDiffAt ℝ (1+1) F x → ContDiffAt ℝ (1+1) W₁ x → ContDiffAt ℝ (1+1) W₂ x → ContDiffAt ℝ (1+1) W₃ x →
    HasFDerivAt F ((ContinuousLinearMap.fst ℝ ℝ ((ℝ×ℝ)×ℝ)).smulRight (chartForward p p k)) x →
    ∃ e':OpenPartialHomeomorph OriginalGeneratorTubeParameters M, x∈e'.source ∧
      EqOn e' (H.horizonOriginalActualPhysicalTube γ E₁ E₂ N) e'.source := by
  dsimp only
  intro hF h₁C h₂C h₃C hJet
  let Q := OriginalGeneratorTubeParameters
  let x : Q := (s,(0,0))
  let p := γ s
  let e := extChartAt STModel p
  let o := e p
  let T : Q→L[ℝ]ℝ := ContinuousLinearMap.fst ℝ _ _
  let R : Q→L[ℝ]((ℝ×ℝ)×ℝ) := ContinuousLinearMap.snd ℝ _ _
  let S₀ : Q→L[ℝ](ℝ×ℝ) := (ContinuousLinearMap.fst ℝ _ _).comp R
  let a : Q→L[ℝ]ℝ := (ContinuousLinearMap.fst ℝ _ _).comp S₀
  let d : Q→L[ℝ]ℝ := (ContinuousLinearMap.snd ℝ _ _).comp S₀
  let r : Q→L[ℝ]ℝ := (ContinuousLinearMap.snd ℝ _ _).comp R
  let b := fun z:Q => γ z.1
  let u := fun z:Q => z.2.1.1 • E₁ z.1+z.2.1.2 • E₂ z.1
  let c := fun z:Q => H.horizonOriginalCentralPhysicalDisk γ E₁ E₂ z.1 z.2.1
  let v := fun z:Q => z.2.2 • N z.1 z.2.1
  let W₁ := fun z:Q => chartForward p (b z) (E₁ z.1)
  let W₂ := fun z:Q => chartForward p (b z) (E₂ z.1)
  let W₃ := fun z:Q => chartForward p (c z) (N z.1 z.2.1)
  let m := chartForward p p
  have hsrc : p∈e.source := mem_extChartAt_source p
  have hb : ContinuousAt b x := hc.comp (f:=(Prod.fst : Q→ℝ)) continuous_fst.continuousAt
  have hu₀ : u x=0 := by simp only [u,x,Prod.fst_zero,Prod.snd_zero,zero_smul,add_zero]
  have hv₀ : v x=0 := by change (0:ℝ) • _ = _; rw [zero_smul]
  have hcx : c x=p := by change H.actualExpBase (b x,u x)=p; rw [hu₀]; exact congrArg Prod.fst (H.actualExpPhase_zero_launch p)
  have hWx : W₃ x=m (N s 0) := by change chartForward p (c x) (N s 0)=_; rw [hcx]
  have hu : (fun z:Q => chartForward p (b z) (u z))=(fun z:Q => a z • W₁ z+d z • W₂ z) := by
    funext z
    let m' := chartForward p (b z)
    change m' (z.2.1.1 • E₁ z.1+z.2.1.2 • E₂ z.1)=z.2.1.1 • m' (E₁ z.1)+z.2.1.2 • m' (E₂ z.1)
    exact (m'.map_add _ _).trans (congrArg₂ (·+·) (m'.map_smul _ _) (m'.map_smul _ _))
  have hv : (fun z:Q => chartForward p (c z) (v z))=(fun z:Q => r z • W₃ z) := by
    funext z
    exact (chartForward p (c z)).map_smul z.2.2 (N z.1 z.2.1)
  have hUC : ContDiffAt ℝ (1+1) (fun z:Q => chartForward p (b z) (u z)) x := by
    rw [hu]; exact (a.contDiff.contDiffAt.smul h₁C).add (d.contDiff.contDiffAt.smul h₂C)
  have hVC : ContDiffAt ℝ (1+1) (fun z:Q => chartForward p (c z) (v z)) x := by
    rw [hv]; exact r.contDiff.contDiffAt.smul h₃C
  have hJ₁ := horizon_actual_tube_zero_height_velocity_jet a.hasFDerivAt
    (show HasFDerivAt W₁ (fderiv ℝ W₁ x) x from (h₁C.differentiableAt (by decide)).hasFDerivAt) (show a x=0 from rfl)
  have hJ₂ := horizon_actual_tube_zero_height_velocity_jet d.hasFDerivAt
    (show HasFDerivAt W₂ (fderiv ℝ W₂ x) x from (h₂C.differentiableAt (by decide)).hasFDerivAt) (show d x=0 from rfl)
  have hJ₃ := horizon_actual_tube_zero_height_velocity_jet r.hasFDerivAt
    (show HasFDerivAt W₃ (fderiv ℝ W₃ x) x from (h₃C.differentiableAt (by decide)).hasFDerivAt) (show r x=0 from rfl)
  let A := T.smulRight (m k)
  let B := a.smulRight (W₁ x)+d.smulRight (W₂ x)
  let C := r.smulRight (W₃ x)
  have hB : HasFDerivAt (fun z:Q => chartForward p (b z) (u z)) B x := hu.symm ▸ hJ₁.add hJ₂
  have hC : HasFDerivAt (fun z:Q => chartForward p (c z) (v z)) C x := hv.symm ▸ hJ₃
  obtain ⟨hSrc,hSmooth,hDeriv⟩ := H.other_end_actual_native_double_exp_at_rest_has_the_joint_physical_differential_and_genuine_C2
    b u v x p hsrc hb hu₀ hv₀ A B C hF hUC hVC hJet hB hC
  let G := chartB (coordTensor H.g p) o
  have hRead (v w:TVec p) : G (m v) (m w)=H.g p v w := by
    change chartB (coordTensor H.g p) (e p) (chartForward p p v) (chartForward p p w)=_
    rw [chartB_read_at_source _ p p hsrc,chartBackward_forward p p hsrc v,chartBackward_forward p p hsrc w]
  have hL : LightScreen G (m k) (W₁ x) (W₂ x) := ⟨(hRead _ _).trans hs.kX,(hRead _ _).trans hs.kY,
    (hRead _ _).trans hs.XX,(hRead _ _).trans hs.YY,(hRead _ _).trans hs.XY⟩
  obtain ⟨J,hJ⟩ := hL.actual_original_tube_parameter_columns_equiv (chartB_symm H.g H.lorentz p o)
    ((hRead k k).trans hk) ((hRead k _).trans h₁) ((hRead _ _).trans h₂) ((hRead _ _).trans h₃)
  have hDJ : A+B+C=J.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro z
    change z.1 • m k+(z.2.1.1 • W₁ x+z.2.1.2 • W₂ x)+z.2.2 • W₃ x=J z
    rw [hWx,hJ]; abel
  apply horizon_generator_actual_tube_local_inverse_from_written (H.horizonOriginalActualPhysicalTube γ E₁ E₂ N)
    x p horizon_generator_original_tube_parameters_finrank hSrc hSmooth
  change Injective (fderiv ℝ (e ∘ H.horizonOriginalActualPhysicalTube γ E₁ E₂ N) x)
  change HasFDerivAt (e ∘ H.horizonOriginalActualPhysicalTube γ E₁ E₂ N) (A+B+C) x at hDeriv
  rw [hDeriv.fderiv,hDJ]
  exact J.injective

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_true_original_two_launch_tube_has_an_inverse_at_each_genuine_smooth_null_frame
