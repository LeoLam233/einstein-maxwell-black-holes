import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! The actual weighted dual pairing of C30R L5017–20: an
annihilator in L²(ω⁻¹ μ) is represented in the ordinary integral
pairing by ξ=ω⁻¹ g in L²(ω μ). Absolutely continuous conversion
preserves its nontriviality with no uniform lower bound on ω. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

def SpinWeightedMeasure (μ : Measure X) (ω : X→ℝ≥0) : Measure X :=
  μ.withDensity (fun x=>(ω x:ℝ≥0∞))

abbrev SpinWeightedL2 (E : Type*) [NormedAddCommGroup E] (μ : Measure X) (ω : X→ℝ≥0) :=
  Lp E 2 (SpinWeightedMeasure μ ω)

def spinWeightedDualRead (μ : Measure X) (ω : X→ℝ≥0)
    (g : SpinWeightedL2 E μ (fun x=>(ω x)⁻¹)) (x : X) : E :=
  ((ω x:ℝ)⁻¹)•g x

theorem actual_spinWeightedDualRead_memLp (μ : Measure X) (ω : X→ℝ≥0)
    (hω : Measurable ω) (pω : ∀ x,0<ω x)
    (g : SpinWeightedL2 E μ (fun x=>(ω x)⁻¹)) :
    MemLp (spinWeightedDualRead μ ω g) 2 (SpinWeightedMeasure μ ω) := by
  let f := spinWeightedDualRead μ ω g
  have wI : Measurable (fun x=>(ω x)⁻¹) := hω.inv
  have mF : AEStronglyMeasurable f (SpinWeightedMeasure μ ω) :=
    (hω.coe_nnreal_real.inv.stronglyMeasurable.smul (Lp.stronglyMeasurable g)).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm mF).mpr
  change Integrable (fun x=>‖f x‖^2) (μ.withDensity fun x=>(ω x:ℝ≥0∞))
  rw [integrable_withDensity_iff_integrable_coe_smul hω]
  have GI := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have I := (integrable_withDensity_iff_integrable_coe_smul wI).mp GI
  convert I using 1
  funext x
  change (ω x:ℝ)*‖((ω x:ℝ)⁻¹)•g x‖^2=((ω x)⁻¹:ℝ≥0)*(‖g x‖^2)
  have hn : 0<(ω x:ℝ) := by exact_mod_cast pω x
  rw [NNReal.coe_inv,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le),mul_pow]
  field_simp [hn.ne']

theorem actual_spinWeightedDualRead_pair (μ : Measure X) (ω : X→ℝ≥0)
    (hω : Measurable ω) (g t : SpinWeightedL2 E μ (fun x=>(ω x)⁻¹)) :
    inner ℝ g t=∫ x,inner ℝ (spinWeightedDualRead μ ω g x) (t x) ∂μ := by
  have wI : Measurable (fun x=>(ω x)⁻¹) := hω.inv
  rw [MeasureTheory.L2.inner_def]
  unfold SpinWeightedMeasure
  rw [integral_withDensity_eq_integral_smul wI]
  apply integral_congr_ae
  refine ae_of_all μ (fun x=>?_ )
  change ((ω x)⁻¹:ℝ≥0)•inner ℝ (g x) (t x)=inner ℝ (((ω x:ℝ)⁻¹)•g x) (t x)
  rw [real_inner_smul_left,NNReal.smul_def,NNReal.coe_inv]
  rfl

theorem actual_spinWeightedDualRead_nonzero (μ : Measure X) (ω : X→ℝ≥0)
    (hω : Measurable ω) (pω : ∀ x,0<ω x)
    (g : SpinWeightedL2 E μ (fun x=>(ω x)⁻¹)) (hg : g≠0) :
    ¬ spinWeightedDualRead μ ω g =ᵐ[SpinWeightedMeasure μ ω] 0 := by
  intro H
  have A : μ≪SpinWeightedMeasure μ ω :=
    withDensity_absolutelyContinuous' hω.coe_nnreal_ennreal.aemeasurable
      (ae_of_all μ (fun x=>by exact_mod_cast (pω x).ne'))
  have B : SpinWeightedMeasure μ (fun x=>(ω x)⁻¹)≪μ := withDensity_absolutelyContinuous _ _
  have hG := (B.trans A).ae_le H
  apply hg
  apply Lp.ext
  filter_upwards [hG,Lp.coeFn_zero E 2 (SpinWeightedMeasure μ (fun x=>(ω x)⁻¹))] with x e z
  change ((ω x:ℝ)⁻¹)•g x=0 at e
  have h₀ : (ω x:ℝ)≠0 := by exact_mod_cast (pω x).ne'
  exact ((smul_eq_zero.mp e).resolve_left (inv_ne_zero h₀)).trans z.symm

#print axioms actual_spinWeightedDualRead_memLp
#print axioms actual_spinWeightedDualRead_pair
#print axioms actual_spinWeightedDualRead_nonzero
end
end EMClassification.Tod3.SpinWeak
