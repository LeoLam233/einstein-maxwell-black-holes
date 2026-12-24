import TOD4_TOD5_S1_ACTUAL_THE_TWO_TRUE_COMPACT_RIM_SIGNS_SURVIVE_SINH_DEFORMATION_AND_A_UNIFORM_SMOOTHING_ERROR
import TOD4_TOD5_S1_ACTUAL_THE_ORIGINAL_SIGNED_CLOCK_AND_TRUE_ANNULAR_CUTOFF_DEFINE_ONE_COMMON_DEFORMED_HEIGHT_IN_EVERY_WRITER_R2

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section

set_option maxHeartbeats 6000000 in
/-- Fix the physical time band first. One value accuracy
for the eventual partition blend then preserves the
actual upper and lower artificial rim signs and the
time-annulus cost. The cutoff is used only where it is
really one on the two compact rims and may vary in the
genuinely old annulus. -/
theorem actualS1_one_native_blend_height_tolerance_keeps_the_real_compact_rims_and_original_time_frontier
    {Q : Type*} [TopologicalSpace Q] (K P F : Set Q)
    (Pc : IsCompact P) (Fc : IsCompact F) (PK : P⊆K) (FK : F⊆K)
    (s σ χ lo hi : Q→ℝ) (σP : ContinuousOn σ P) (σF : ContinuousOn σ F)
    (Pneg : ∀ y∈P,σ y<0) (Fpos : ∀ y∈F,0<σ y)
    (Ph : ∀ y∈P,s y=hi y) (Fh : ∀ y∈F,s y=lo y)
    (one : ∀ y∈P∪F,χ y=1)
    (ρ a ε : ℝ) (ρ₀ : 0<ρ) (a₀ : 0<a) (ε₀ : 0<ε) :
    let sε := fun y=>s y-ε*(χ y*Real.sinh (a*σ y))
    (∀ y∈K,|sε y-s y|≤ρ/6) →
    ∃ d>0,∀ h : Q→ℝ,(∀ y∈K,|h y-sε y|≤d)→
      (∀ y∈K,|h y-s y|≤ρ/3) ∧
      (∀ y∈P,hi y<h y) ∧ (∀ y∈F,h y<lo y) := by
  intro sε price
  obtain ⟨c,c₀,rim⟩ :=
    actualS1_true_compact_rim_signs_survive_the_actual_sinh_height_move_and_uniform_smoothing
      P F Pc Fc σ s lo hi σP σF Pneg Fpos Ph Fh a ε a₀ ε₀
  let d := min c (ρ/6)
  refine ⟨d,lt_min c₀ (by positivity),?_⟩
  intro h err
  have hR : ∀ y∈P∪F,|h y-(s y-ε*Real.sinh (a*σ y))|≤c := by
    intro y Y
    have YK : y∈K := Y.elim (fun Y=>PK Y) (fun Y=>FK Y)
    have L := (err y YK).trans (min_le_left c (ρ/6))
    simpa only [sε,one y Y,one_mul] using L
  obtain ⟨p,f⟩ := rim h hR
  refine ⟨?_,fun y Y=>(lt_add_of_pos_right _ c₀).trans_le (p y Y),?_⟩
  · intro y Y
    have e := (err y Y).trans (min_le_right c (ρ/6))
    exact (abs_sub_le (h y) (sε y) (s y)).trans (by linarith only [e,price y Y])
  · intro y Y
    linarith only [f y Y,c₀]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_one_native_blend_height_tolerance_keeps_the_real_compact_rims_and_original_time_frontier
