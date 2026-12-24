import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Finite

/-! Compact limiting estimates on an arbitrary family of genuine
solutions give one eventual cutoff uniform in *every existing*
solution of the late members. A hypothetical offending solution
is selected on each bad index; the other indices use the given
original seed at parameter one. This logic imposes no existence
or uniformity on an as yet unsolved positive parameter. -/
namespace EMClassification.Tod4
open Set Filter
set_option autoImplicit false
noncomputable section

theorem c30rTod2_any_actual_family_of_existing_late_roots_detects_every_failure_of_one_uniform_cutoff
    (X : ℕ→Type*) (seed : ∀ n,X n) (good : ∀ n,X n→Prop)
    (paid : ∀ choice : ∀ n,X n,∀ᶠ n in atTop,good n (choice n)) :
    ∀ᶠ n in atTop,∀ x : X n,good n x := by
  classical
  have detect (n : ℕ) : ∃ x : X n,(∃ y : X n,¬good n y)→¬good n x := by
    by_cases h : ∃ y : X n,¬good n y
    · obtain ⟨x,bad⟩ := h
      exact ⟨x,fun _=>bad⟩
    · exact ⟨seed n,fun b=>(h b).elim⟩
  choose f read using detect
  filter_upwards [paid f] with n h
  intro x
  by_contra hₓ
  exact read n ⟨x,hₓ⟩ h

theorem c30rTod2_the_same_original_seeds_allow_one_uniform_late_cutoff_for_all_existing_normalized_roots_on_the_real_parameter_band
    (X : ℕ→Type*) (I : Set ℝ) (one : (1:ℝ)∈I)
    (Z good : ∀ n,ℝ→X n→Prop)
    (seed : ∀ n,X n) (original : ∀ n,Z n 1 (seed n))
    (paid : ∀ (t : ℕ→ℝ) (u : ∀ n,X n),
      (∀ n,t n∈I)→(∀ n,Z n (t n) (u n))→∀ᶠ n in atTop,good n (t n) (u n)) :
    ∀ᶠ n in atTop,∀ t∈I,∀ u,Z n t u→good n t u := by
  let R (n : ℕ) := Σ t : I,{u : X n // Z n t.val u}
  let z (n : ℕ) : R n := ⟨⟨1,one⟩,⟨seed n,original n⟩⟩
  have uniform := c30rTod2_any_actual_family_of_existing_late_roots_detects_every_failure_of_one_uniform_cutoff
    R z (fun n x=>good n x.1.val x.2.val) (fun f=>
      paid (fun n=>(f n).1.val) (fun n=>(f n).2.val) (fun n=>(f n).1.property) (fun n=>(f n).2.property))
  filter_upwards [uniform] with n h
  intro t T u U
  exact h ⟨⟨t,T⟩,⟨u,U⟩⟩

theorem c30rTod2_all_original_comparison_spheres_have_one_late_cutoff_uniform_in_every_existing_solution_without_assuming_continuation
    {I R : Type*} [Finite I] (radius : I→R)
    (X : ℕ→Type*) (band : Set ℝ) (one : (1:ℝ)∈band)
    (Z : ∀ n,ℝ→X n→Prop)
    (measured : ∀ n,I→R→ℝ→X n→Prop)
    (seed : ∀ n,X n) (original : ∀ n,Z n 1 (seed n))
    (paid : ∀ i (t : ℕ→ℝ) (u : ∀ n,X n), (∀ n,t n∈band)→(∀ n,Z n (t n) (u n))→
      ∀ᶠ n in atTop,measured n i (radius i) (t n) (u n)) :
    ∃ N : ℕ,∀ n≥N,∀ t∈band,∀ u,Z n t u→∀ i,measured n i (radius i) t u := by
  apply eventually_atTop.mp
  exact c30rTod2_the_same_original_seeds_allow_one_uniform_late_cutoff_for_all_existing_normalized_roots_on_the_real_parameter_band
    X band one Z (fun n t u=>∀ i,measured n i (radius i) t u) seed original
    (fun t u dom solved=>Filter.eventually_all.mpr (fun i=>paid i t u dom solved))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_any_actual_family_of_existing_late_roots_detects_every_failure_of_one_uniform_cutoff
#print axioms EMClassification.Tod4.c30rTod2_the_same_original_seeds_allow_one_uniform_late_cutoff_for_all_existing_normalized_roots_on_the_real_parameter_band
#print axioms EMClassification.Tod4.c30rTod2_all_original_comparison_spheres_have_one_late_cutoff_uniform_in_every_existing_solution_without_assuming_continuation