import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-! The actual variable principal coefficient acts on the physical
L² gradient fibre by bounded multiplication; pointwise ellipticity
gives coercivity of exactly the integrated quadratic form. -/
namespace EMClassification.Tod4
open Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section

variable {X G : Type*} [MeasurableSpace X]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable (μ : Measure X)

abbrev StationaryGradientL2 := Lp G 2 μ

theorem stationaryGraphL2Coefficient_measurable
    (A : X → G →L[ℝ] G) (hA : AEStronglyMeasurable A μ) (f : StationaryGradientL2 (G:=G) μ) :
    AEStronglyMeasurable (fun x => A x (f x)) μ := by
  have hC : Continuous (fun w : (G →L[ℝ] G)×G => w.1 w.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hC.comp_aestronglyMeasurable (hA.prodMk (Lp.aestronglyMeasurable f))

theorem stationaryGraphL2Coefficient_mem
    (A : X → G →L[ℝ] G) (hA : AEStronglyMeasurable A μ)
    (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖A x‖≤C) (f : StationaryGradientL2 (G:=G) μ) :
    MemLp (fun x => A x (f x)) 2 μ :=
  (Lp.memLp f).of_le_mul (stationaryGraphL2Coefficient_measurable μ A hA f)
    (hC.mono fun x hx => ((A x).le_opNorm (f x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))

def stationaryGraphL2Coefficient
    (A : X → G →L[ℝ] G) (hA : AEStronglyMeasurable A μ)
    (C : ℝ) (C0 : 0 ≤ C) (hC : ∀ᵐ x ∂μ, ‖A x‖≤C) :
    StationaryGradientL2 (G:=G) μ →L[ℝ] StationaryGradientL2 (G:=G) μ := by
  let T : StationaryGradientL2 (G:=G) μ → StationaryGradientL2 (G:=G) μ :=
    fun f => (stationaryGraphL2Coefficient_mem μ A hA C hC f).toLp (fun x => A x (f x))
  have hT (f : StationaryGradientL2 (G:=G) μ) : (T f : X → G) =ᵐ[μ] fun x => A x (f x) :=
    MemLp.coeFn_toLp _
  let L : StationaryGradientL2 (G:=G) μ →ₗ[ℝ] StationaryGradientL2 (G:=G) μ :=
    { toFun := T
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [hT (f+g),hT f,hT g,Lp.coeFn_add f g,Lp.coeFn_add (T f) (T g)] with x a b c d e
        change T (f+g) x = (T f+T g) x
        rw [a,e,d]
        change A x (f x+g x)=T f x+T g x
        rw [b,c,map_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [hT (c • f),hT f,Lp.coeFn_smul c f,Lp.coeFn_smul c (T f)] with x a b d e
        change T (c • f) x = (c • T f) x
        rw [a,e,d]
        change A x (c • f x)=c • T f x
        rw [b,map_smul] }
  refine L.mkContinuous C (fun f => ?_)
  change ‖T f‖ ≤ C*‖f‖
  rw [show T f = (stationaryGraphL2Coefficient_mem μ A hA C hC f).toLp
      (fun x => A x (f x)) from rfl,Lp.norm_toLp,Lp.norm_def]
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (stationaryGraphL2Coefficient_measurable μ A hA f)
    (hC.mono fun x hx => ((A x).le_opNorm (f x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) 2
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) h).trans_eq
    (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal C0])

theorem stationaryGraphL2Coefficient_ae_read
    (A : X → G →L[ℝ] G) (hA : AEStronglyMeasurable A μ)
    (C : ℝ) (C0 : 0 ≤ C) (hC : ∀ᵐ x ∂μ, ‖A x‖≤C) (f : StationaryGradientL2 (G:=G) μ) :
    ((stationaryGraphL2Coefficient μ A hA C C0 hC f : StationaryGradientL2 (G:=G) μ) : X→G) =ᵐ[μ]
      fun x => A x (f x) :=
  MemLp.coeFn_toLp (stationaryGraphL2Coefficient_mem μ A hA C hC f)

theorem stationaryGraphL2Coefficient_elliptic
    (A : X → G →L[ℝ] G) (hA : AEStronglyMeasurable A μ)
    (C κ : ℝ) (C0 : 0 ≤ C) (hC : ∀ᵐ x ∂μ, ‖A x‖≤C)
    (hEll : ∀ᵐ x ∂μ, ∀ u : G, κ * ‖u‖^2 ≤ inner ℝ (A x u) u)
    (f : StationaryGradientL2 (G:=G) μ) :
    κ*‖f‖^2 ≤ inner ℝ (stationaryGraphL2Coefficient μ A hA C C0 hC f) f := by
  let T := stationaryGraphL2Coefficient μ A hA C C0 hC
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,
    ←integral_const_mul]
  refine integral_mono_ae ((MeasureTheory.L2.integrable_inner f f).const_mul κ)
    (MeasureTheory.L2.integrable_inner (T f) f) ?_
  filter_upwards [hEll,stationaryGraphL2Coefficient_ae_read μ A hA C C0 hC f] with x hx hr
  rw [hr,real_inner_self_eq_norm_sq]
  exact hx _

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.stationaryGraphL2Coefficient_measurable
#print axioms EMClassification.Tod4.stationaryGraphL2Coefficient_ae_read
#print axioms EMClassification.Tod4.stationaryGraphL2Coefficient_elliptic