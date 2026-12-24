import TOD6_HORIZON_WEAK_DIVERGENCE_SOURCE_LIPSCHITZ_LIMIT_R4
import TOD6_HORIZON_SCALED_MOLLIFICATION_VALUE_LIMIT
import TOD6_HORIZON_UNIT_KERNEL_R2
import TOD6_HORIZON_SCALED_MOLLIFICATION_LIP_R2
import TOD6_HORIZON_SCALED_MOLLIFICATION_AE_LIMIT_R2
import TOD6_HORIZON_SCALED_MOLLIFICATION_SUPPORT_R2
import TOD6_HORIZON_WEAK_DIVERGENCE_LIPSCHITZ_LIMIT_R4

open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- Close the actual weak divergence inequality under compactly
supported Lipschitz tests with the same support margin. No assumed
smooth-approximation property occurs in the conclusion's inputs. -/
theorem actualGraph_rough_test_same_signed_equation
    {ι : Type*} [Fintype ι] (e : ι → SpaceModel)
    (q : ι → SpaceModel → ℝ) (hq : ∀ i, Integrable (q i) (volume : Measure SpaceModel))
    (g : SpaceModel → ℝ) (hg : Integrable g (volume : Measure SpaceModel))
    (x₀ : SpaceModel) {R R' : ℝ} (hR : R < R')
    (hWeak : ∀ φ : SpaceModel → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      tsupport φ ⊆ ball x₀ R' →
      (∫ x, (∑ i, q i x * fderiv ℝ φ x (e i))+g x*φ x)=0) :
    ∀ (u : SpaceModel → ℝ) (C : NNReal) (B : ℝ), LipschitzWith C u → (∀ x, |u x| ≤ B) →
      (∀ x, R < ‖x-x₀‖ → u x = 0) →
      (∫ x, (∑ i, q i x * fderiv ℝ u x (e i))+g x*u x)=0 := by
  intro u C B hU hB hU₀
  let δ := (R'-R)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let r := fun n : ℕ => δ*((n:ℝ)+1)⁻¹
  have hr (n : ℕ) : 0 < r n := by
    dsimp [r]
    positivity
  have h₁ (n : ℕ) : ((n:ℝ)+1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hrb (n : ℕ) : R+r n < R' := by
    have h : r n ≤ δ := by simpa only [r,mul_one] using mul_le_mul_of_nonneg_left (h₁ n) hδ.le
    dsimp [δ] at h
    linarith
  have hN : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hr₀ : Tendsto r atTop (𝓝 0) := by
    simpa only [r,mul_zero,Function.comp_apply] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hN)
  obtain ⟨hK,hKPos,hKc,hMass,hK₀⟩ := horizonUnitKernel_props
  let φ := fun n => horizonScaledMollification u horizonUnitKernel (r n)
  have hSmooth (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ n) :=
    horizonScaledMollification_contDiff u horizonUnitKernel hU.continuous hK hKc (hr n).ne'
  have hBox (n : ℕ) : tsupport (φ n) ⊆ ball x₀ R' := by
    have h := (horizonScaledMollification_compactly_supported u horizonUnitKernel x₀ (hr n).le hU₀ hK₀).1
    intro x hx
    exact (show dist x x₀ ≤ R+r n*1 from h hx).trans_lt (by simpa using hrb n)
  have hBd (n : ℕ) (x : SpaceModel) : ‖fderiv ℝ (φ n) x‖ ≤ C :=
    horizonScaledMollification_fderiv_uniform u horizonUnitKernel hU hK hKc.continuous hKPos hMass (r n) x
  have hMeas (n : ℕ) (i : ι) :
      AEStronglyMeasurable (fun x => fderiv ℝ (φ n) x (e i)) (volume : Measure SpaceModel) :=
    (((hSmooth n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have hLim (i : ι) := horizonScaledMollification_fderiv_ae_limit u horizonUnitKernel hU hK
    (hKc.of_le (by norm_num)) hMass (e i) zero_le_one (horizonUnitKernel_fderiv_props (e i)).2
    (horizonUnitKernel_fderiv_props (e i)).1 r hr hr₀
  have hBV (n : ℕ) (x : SpaceModel) : |φ n x| ≤ B :=
    horizonScaledMollification_uniform_value u horizonUnitKernel hU.continuous hK hKc.continuous
      hKPos hMass hB (r n) x
  have hLV : ∀ᵐ x ∂(volume : Measure SpaceModel), Tendsto (fun n => φ n x) atTop (𝓝 (u x)) :=
    Eventually.of_forall (horizonScaledMollification_tendsto_value u horizonUnitKernel hU
      hK hKc.continuous hKPos hMass hK₀ r (fun n => (hr n).le) hr₀)
  have Z (n : ℕ) := hWeak (φ n) (hSmooth n) (hBox n)
  have pos := horizon_weak_divergence_source_lipschitz_limit e volume q g hq hg φ u hBd hBV hMeas
    (fun n => (hSmooth n).continuous.aestronglyMeasurable) hLim hLV
    (fun n => le_of_eq (Z n).symm)
  have E (v : SpaceModel→ℝ) :
      (fun x=>(∑ i,-(q i x)*fderiv ℝ v x (e i))+(-(g x))*v x)=
      (fun x=> -((∑ i,q i x*fderiv ℝ v x (e i))+g x*v x)) := by
    funext x
    simp only [neg_mul,Finset.sum_neg_distrib,neg_add]
  have neg := horizon_weak_divergence_source_lipschitz_limit e volume (fun i x=> -(q i x))
    (fun x=> -(g x)) (fun i=>(hq i).neg) hg.neg φ u hBd hBV hMeas
    (fun n => (hSmooth n).continuous.aestronglyMeasurable) hLim hLV
    (fun n=>by
      rw [show (fun x=>(∑ i,-(q i x)*fderiv ℝ (φ n) x (e i))+(-(g x))*φ n x)=_
           from E (φ n),integral_neg,Z n,neg_zero])
  rw [show (fun x=>(∑ i,-(q i x)*fderiv ℝ u x (e i))+(-(g x))*u x)=_ from E u,integral_neg] at neg
  exact le_antisymm (neg_nonneg.mp neg) pos

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_rough_test_same_signed_equation