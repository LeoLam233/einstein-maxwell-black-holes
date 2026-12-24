import TOD4_TOD5_GRAPH_ACTUAL_UNIFORMLY_CONTROLLED_SCALED_FACTORS_PRESERVE_THE_TRUE_NATIVE_ERROR_WEIGHT_R4
import Mathlib.Analysis.Calculus.ContDiff.Operations
namespace EMClassification.Tod4
open Set Function Filter Topology WedgeEdge
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNHJointParameterNativeWord :
    List Ix4→((ℝ×SpaceTimeModel)→ℝ)→(ℝ×SpaceTimeModel)→ℝ
  | [], f=>f
  | i::I, f=>fun q=>fderiv ℝ (actualNHJointParameterNativeWord I f) q (0,eAxis i)

theorem actualNH_the_parameterized_actual_spatial_words_are_smooth_on_the_same_joint_native_room
    (O : Set (ℝ×SpaceTimeModel)) (OO : IsOpen O)
    (f : (ℝ×SpaceTimeModel)→ℝ) (F : ContDiffOn ℝ ∞ f O) (I : List Ix4) :
    ContDiffOn ℝ ∞ (actualNHJointParameterNativeWord I f) O := by
  induction I with
  | nil => exact F
  | cons i I ih => exact (ih.fderiv_of_isOpen OO (by simp)).clm_apply contDiffOn_const

set_option maxHeartbeats 6200000 in
/-- At a fixed true angular phase only the original coordinates
are differentiated. In the product chart this is the genuine
vector (0,eᵢ), even if the phase is later read as -log ε. -/
theorem actualNH_actual_words_on_each_fixed_circular_parameter_read_the_same_joint_physical_spatial_columns
    (O : Set (ℝ×SpaceTimeModel)) (OO : IsOpen O) (f : (ℝ×SpaceTimeModel)→ℝ)
    (F : ContDiffOn ℝ ∞ f O) (κ : ℝ) (I : List Ix4) :
    EqOn (gncActualOrdinaryWord I (fun x=>f (κ,x)))
      (fun x=>actualNHJointParameterNativeWord I f (κ,x)) ((fun x : SpaceTimeModel=>(κ,x)) ⁻¹' O) := by
  let j : SpaceTimeModel→ℝ×SpaceTimeModel := fun x=>(κ,x)
  let L : SpaceTimeModel→L[ℝ](ℝ×SpaceTimeModel) :=
    (0 : SpaceTimeModel→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ SpaceTimeModel)
  have jC : Continuous j := continuous_const.prodMk continuous_id
  have V : IsOpen (j ⁻¹' O) := OO.preimage jC
  have jD (x : SpaceTimeModel) : HasFDerivAt j L x :=
    (hasFDerivAt_const (c:=κ) x).prodMk (hasFDerivAt_id x)
  induction I with
  | nil => intro x _; rfl
  | cons i I ih =>
    intro x X
    have E : gncActualOrdinaryWord I (fun y=>f (κ,y))=ᶠ[𝓝 x]
        (actualNHJointParameterNativeWord I f∘j) :=
      (V.eventually_mem X).mono (fun y Y=>ih Y)
    have D := ((actualNH_the_parameterized_actual_spatial_words_are_smooth_on_the_same_joint_native_room
      O OO f F I).contDiffAt (OO.mem_nhds X)).differentiableAt (by simp)
    change fderiv ℝ (gncActualOrdinaryWord I (fun y=>f (κ,y))) x (eAxis i)=_
    rw [E.fderiv_eq,(D.hasFDerivAt.comp x (jD x)).fderiv]
    rfl

/-- The real parameter can traverse the periodic circle
arbitrarily often. Its compact representatives give one
uniform bound on all original finite spatial words of this
same smooth family, with no scale derivative hypothesis. -/
theorem actualNH_compact_representatives_of_the_original_phase_family_pay_uniform_native_words
    (O : Set (ℝ×SpaceTimeModel)) (OO : IsOpen O) (J : Set ℝ) (K : Set SpaceTimeModel)
    (JC : IsCompact J) (KC : IsCompact K) (jo : J×ˢK⊆O)
    (f : (ℝ×SpaceTimeModel)→ℝ) (F : ContDiffOn ℝ ∞ f O)
    (κ : ℝ→ℝ) (range : ∀ ε∈Ioo (0:ℝ) 1,κ ε∈J) :
    ActualNHPricedNativeWordError K (fun _=>1) (fun ε x=>f (κ ε,x)) := by
  intro I
  have JC' : IsCompact (J×ˢK) := JC.prod KC
  have cd := (actualNH_the_parameterized_actual_spatial_words_are_smooth_on_the_same_joint_native_room
    O OO f F I).continuousOn.mono jo
  obtain ⟨B,BC⟩ := JC'.exists_bound_of_continuousOn cd
  refine ⟨|B|,abs_nonneg _,?_⟩
  intro ε E x X
  have XJ : (κ ε,x)∈J×ˢK := ⟨range ε E,X⟩
  rw [actualNH_actual_words_on_each_fixed_circular_parameter_read_the_same_joint_physical_spatial_columns
    O OO f F (κ ε) I (jo XJ),mul_one]
  exact (show |actualNHJointParameterNativeWord I f (κ ε,x)|≤B from BC _ XJ).trans (le_abs_self _)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualNH_the_parameterized_actual_spatial_words_are_smooth_on_the_same_joint_native_room
#print axioms EMClassification.Tod4.actualNH_actual_words_on_each_fixed_circular_parameter_read_the_same_joint_physical_spatial_columns
#print axioms EMClassification.Tod4.actualNH_compact_representatives_of_the_original_phase_family_pay_uniform_native_words
