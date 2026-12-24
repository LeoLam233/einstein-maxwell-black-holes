import TOD2_NORM_HARMONIC_ACTUAL_BOUNDED_ANCHORED_INVERSE_R9
import TOD2_NORM_HARMONIC_ACTUAL_FIXED_NEWTON_CUTOFF_R2
import Mathlib.Analysis.SpecificLimits.Basic

/-! The genuinely fixed Newton kernel, with one origin subtraction,
is a bounded inverse on the physical long-range Hölder source
class. This chooses the compact intermediary cutoff and mollifier
scales, instead of leaving a right-inverse premise in the proof. -/
namespace EMClassification
open Set Filter
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_fixed_whole_anchored_inverse
    (δ α:ℝ) (δ0:0<δ) (δ1:δ<1) (α0:0<α) (α1:α<1) :
    ∃ K≥0,NormActualHarmonicAnchoredInversePrice δ α K := by
  obtain ⟨F,_,Flat,Supp,P,L,L0,H⟩ := norm_actual_Harmonic_fixed_bump_support_and_Holder α α0 α1.le
  let r : ℕ→ℝ := fun n=>1/((n:ℝ)+1)
  have R0 (n:ℕ):0<r n := one_div_pos.mpr (by positivity)
  have R1 (n:ℕ):r n≤1 := by
    unfold r
    exact (div_le_one (by positivity : 0<(n:ℝ)+1)).2 (by exact le_add_of_nonneg_left (Nat.cast_nonneg n))
  have Rt : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact norm_actual_harmonic_bounded_original_anchored_inverse normActualHarmonicFixedBump
    F.continuous (fun x=>(P x).1) (fun x=>(P x).2) Supp Flat δ α L
    δ0 δ1 α0 α1 L0 H r R0 R1 Rt

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_fixed_whole_anchored_inverse
