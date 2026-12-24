import TOD6_HORIZON_SOBOLEV_THREE_R2
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! The H¹ Sobolev extension uses the same L² representative
on the same finite physical box, not a separate L⁶ limit. The
smooth 2→6 C30R estimate supplies the two core estimates. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
local instance : Fact (1 ≤ (6:ℝ≥0∞)) := ⟨by norm_num⟩

def actualFiniteL6_readL2_mem (f : Lp ℝ 6 μ) : Lp ℝ 2 μ :=
  ((Lp.memLp f).mono_exponent (by norm_num : (2:ℝ≥0∞)≤6)).toLp f

theorem actualFiniteL6_readL2_ae (f : Lp ℝ 6 μ) :
    (actualFiniteL6_readL2_mem μ f : X→ℝ)=ᵐ[μ] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (by norm_num : (2:ℝ≥0∞)≤6))

def actualFiniteL6_toL2 : Lp ℝ 6 μ →L[ℝ] Lp ℝ 2 μ := by
  let T := actualFiniteL6_readL2_mem μ
  let L : Lp ℝ 6 μ →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := T
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [actualFiniteL6_readL2_ae μ (f+g),actualFiniteL6_readL2_ae μ f,
          actualFiniteL6_readL2_ae μ g,Lp.coeFn_add f g,Lp.coeFn_add (T f) (T g)] with x a b c d e
        change T (f+g) x=(T f+T g) x
        rw [a,e,d]
        change f x+g x=T f x+T g x
        rw [b,c]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [actualFiniteL6_readL2_ae μ (c • f),actualFiniteL6_readL2_ae μ f,
          Lp.coeFn_smul c f,Lp.coeFn_smul c (T f)] with x a b d e
        change T (c • f) x=(c • T f) x
        rw [a,e,d]
        change c • f x=c • T f x
        rw [b] }
  let M : ℝ≥0∞ := μ univ^(1/3:ℝ)
  have hM : M≠⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by finiteness)).ne
  refine L.mkContinuous M.toReal (fun f => ?_)
  have h : eLpNorm (f : X→ℝ) 2 μ ≤ eLpNorm (f : X→ℝ) 6 μ*M := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (2:ℝ≥0∞)≤6)
      (Lp.aestronglyMeasurable f)
    convert h using 1
    simp only [M]
    norm_num
  change ‖T f‖≤M.toReal*‖f‖
  unfold T actualFiniteL6_readL2_mem
  rw [Lp.norm_toLp,Lp.norm_def]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hM) h).trans_eq
    (by rw [ENNReal.toReal_mul,mul_comm])

theorem actualFiniteL6_toL2_ae (f : Lp ℝ 6 μ) :
    (actualFiniteL6_toL2 μ f : X→ℝ)=ᵐ[μ] f :=
  actualFiniteL6_readL2_ae μ f

variable {G : Type*} [NormedAddCommGroup G]

theorem actualGraphSobolev_extend_by_same_L2_limit
    (u₆ : ℕ→Lp ℝ 6 μ) (d : ℕ→G) (u : Lp ℝ 2 μ) (g : G)
    (C : ℝ) (hC : 0≤C)
    (hu : Tendsto (fun n => actualFiniteL6_toL2 μ (u₆ n)) atTop (𝓝 u))
    (hg : Tendsto d atTop (𝓝 g))
    (hOne : ∀ n,‖u₆ n‖≤C*‖d n‖)
    (hDiff : ∀ m n,‖u₆ m-u₆ n‖≤C*‖d m-d n‖) :
    ∃ v : Lp ℝ 6 μ, (v : X→ℝ)=ᵐ[μ] u ∧ ‖v‖≤C*‖g‖ := by
  have hc : CauchySeq u₆ := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hc' : 0<C+1 := by linarith
    have hδ : 0<ε/(C+1) := div_pos hε hc'
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq (ε/(C+1)) hδ
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hn' : ‖d m-d n‖ < ε/(C+1) := by simpa only [dist_eq_norm] using hN m hm n hn
    have hdb : ‖d m-d n‖*(C+1)<ε := (lt_div_iff₀ hc').mp hn'
    exact (hDiff m n).trans_lt (by nlinarith only [hdb,norm_nonneg (d m-d n)])
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  have hp : Tendsto (fun n => actualFiniteL6_toL2 μ (u₆ n)) atTop
      (𝓝 (actualFiniteL6_toL2 μ v)) := (actualFiniteL6_toL2 μ).continuous.continuousAt.tendsto.comp hv
  have he : actualFiniteL6_toL2 μ v=u := tendsto_nhds_unique hp hu
  refine ⟨v,(actualFiniteL6_toL2_ae μ v).symm.trans ?_,?_⟩
  · rw [he]
  · exact le_of_tendsto_of_tendsto' hv.norm (tendsto_const_nhds.mul hg.norm) hOne

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFiniteL6_readL2_ae
#print axioms EMClassification.Tod4.actualFiniteL6_toL2_ae
#print axioms EMClassification.Tod4.actualGraphSobolev_extend_by_same_L2_limit