import TOD6_OTHER_END_ACTUAL_WHOLE_MARKED_METRIC_UPPER
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Mul
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Within any marked site's finite inner band, its own exact
radial segment to a fixed sphere has uniformly bounded physical
speed on the original cut. The cutoff outside [0,1] merely makes
a globally continuous curve, and does not change its interior jets. -/
theorem ClassificationInput.other_end_actual_marked_inner_radial_paths_uniform_speed
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (b : ℝ) (hb : E.R₀ < b) :
    ∃ D ≥ 0, ∀ y : SpaceModel, E.R₀ < ‖y‖ → ‖y‖ ≤ b →
      ∃ (z : SpaceModel) (γ : ℝ → S),
        ‖z‖ = b ∧ Continuous γ ∧ γ 0 = E.cutChart y ∧ γ 1 = E.cutChart z ∧
        (∀ s ∈ Ioo (0:ℝ) 1, MDifferentiableAt RModel CutModel γ s) ∧
        ∀ s ∈ Ioo (0:ℝ) 1, H.g ((H.cut.inclusion ∘ γ) s)
          (velocity (H.cut.inclusion ∘ γ) s) (velocity (H.cut.inclusion ∘ γ) s) ≤ D^2/2 := by
  obtain ⟨C,hC,hCost⟩ := H.other_end_actual_whole_marked_metric_uniform_upper E
  let D := Real.sqrt (2*C) * b
  have hb₀ := E.R₀_pos.trans hb
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) hb₀.le
  refine ⟨D,hD,?_⟩
  intro y hy hyb
  let r := ‖y‖
  have hr : 0 < r := E.R₀_pos.trans hy
  let u := r⁻¹ • y
  have hu : ‖u‖ = 1 := by
    rw [show u = r⁻¹ • y from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  let a : ℝ → ℝ := fun s => max 0 (min 1 s)
  let X : ℝ → SpaceModel := fun s => (r+(b-r)*a s) • u
  let z := b • u
  let γ := E.cutChart ∘ X
  have haC : Continuous a := continuous_const.max (continuous_const.min continuous_id)
  have hXC : Continuous X := (continuous_const.add (continuous_const.mul haC)).smul continuous_const
  have hR (s : ℝ) : E.R₀ < ‖X s‖ := by
    have h : 0 ≤ (b-r)*a s := mul_nonneg (sub_nonneg.mpr hyb) (le_max_left _ _)
    have hp : 0 < r+(b-r)*a s := add_pos_of_pos_of_nonneg hr h
    change E.R₀ < ‖(r+(b-r)*a s) • u‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,hu,mul_one]
    linarith only [hy,h]
  have hγ : Continuous γ := E.chartSmooth.continuousOn.comp_continuous hXC hR
  have hX0 : X 0 = y := by
    have h0 : a 0 = 0 := by norm_num [a]
    simp only [X,h0,mul_zero,add_zero,u]
    exact smul_inv_smul₀ hr.ne' _
  have hX1 : X 1 = z := by
    have h1 : a 1 = 1 := by norm_num [a]
    simp [X,h1,z]
  have hZ : ‖z‖ = b := by
    rw [show z = b • u from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hb₀,hu,mul_one]
  have hDX (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      HasDerivAt X ((b-r) • u) s := by
    have hA : a =ᶠ[𝓝 s] id := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      change max 0 (min 1 t) = t
      rw [min_eq_right ht.2.le,max_eq_right ht.1.le]
    have hLine : HasDerivAt (fun t : ℝ => (r + (b-r)*t) • u) ((b-r) • u) s :=
      by simpa only [id_eq,mul_one] using ((((hasDerivAt_id s).const_mul (b-r)).const_add r).smul_const u)
    exact hLine.congr_of_eventuallyEq (hA.mono (fun t ht => by simp only [X,ht,id_eq]))
  have hcMD (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : MDifferentiableAt RModel CutModel X s :=
    mdifferentiableAt_iff_differentiableAt.mpr (hDX s hs).differentiableAt
  refine ⟨z,γ,hZ,hγ,congrArg E.cutChart hX0,congrArg E.cutChart hX1,?_,?_⟩
  · intro s hs
    have hE := E.chartSmooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds (hR s))
    exact (hE.mdifferentiableAt (by simp)).comp s (hcMD s hs)
  · intro s hs
    let v := (b-r) • u
    have hV : mfderiv RModel CutModel X s (show TangentSpace RModel s from (1:ℝ)) = v := by
      rw [mfderiv_eq_fderiv,(hDX s hs).hasFDerivAt.fderiv]
      change (1:ℝ) • v = v
      exact one_smul ℝ v
    have hE := E.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds (hR s))
    have heq : H.cut.inclusion ∘ γ = E.ι ∘ X :=
      funext (fun t => (E.sameCut (hR t)).symm)
    have hvEq : velocity (E.ι ∘ X) s = mfderiv CutModel STModel E.ι (X s) v := by
      unfold velocity
      rw [mfderiv_comp s (hE.mdifferentiableAt (by simp)) (hcMD s hs)]
      change mfderiv CutModel STModel E.ι (X s)
        (mfderiv RModel CutModel X s (show TangentSpace RModel s from (1:ℝ))) = _
      exact congrArg (mfderiv CutModel STModel E.ι (X s)) hV
    rw [heq,hvEq]
    have hv : ‖v‖ ≤ b := by
      change ‖(b-r) • u‖ ≤ b
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hyb),hu,mul_one]
      linarith
    have hPow : ‖v‖^2 ≤ b^2 := pow_le_pow_left₀ (norm_nonneg _) hv _
    refine (hCost (X s) (hR s) v).trans ((mul_le_mul_of_nonneg_left hPow hC.le).trans_eq ?_)
    change C*b^2 = (Real.sqrt (2*C)*b)^2/2
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_marked_inner_radial_paths_uniform_speed



