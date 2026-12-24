import TOD2_REALIZATION_KN_ACTUAL_OUTER_NORMALIZED_GLOBAL_CUT_CLOCK_R2
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_CLOCK_WINDOW_SEPARATION_R2
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! The real integrated KN cutoff is smooth on the entire original
radial exterior. Near the chosen root it is exactly the affine
profile in the smooth collar, and it cannot accumulate at a
different signed collar of the same root. -/
namespace EMClassification.KNConverse
open Set Filter Function ConverseCut
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem kn_actual_radial_smooth_primitive_from_its_exact_derivative
    (O:Set ℝ) (o:IsOpen O) (f q:ℝ→ℝ) (Q:ContDiffOn ℝ ∞ q O)
    (D:∀x∈O,HasDerivAt f (q x) x) : ContDiffOn ℝ ∞ f O := by
  let L:=ContinuousLinearMap.id ℝ ℝ
  have F (x:ℝ) (X:x∈O) : HasFDerivAt f (q x • L) x := by
    have E := (D x X).hasFDerivAt
    have eq : q x • L=ContinuousLinearMap.toSpanSingleton ℝ (q x) := by
      apply ContinuousLinearMap.ext
      intro u
      change q x*u=u*q x
      exact mul_comm _ _
    rw [eq]
    exact E
  have S : ContDiffOn ℝ ∞ (fun x=>q x • L) O := Q.smul contDiffOn_const
  rw [contDiffOn_infty]
  intro n
  cases n with
  | zero =>
      simpa only [Nat.cast_zero,contDiffOn_zero] using
        (show ContinuousOn f O from fun x X=>(D x X).continuousAt.continuousWithinAt)
  | succ n =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen o]
      exact ⟨fun x X=>(F x X).differentiableAt.differentiableWithinAt,by simp,
        (S.of_le (by simp)).congr (fun x X=>(F x X).fderiv)⟩

theorem kn_actual_original_cut_clock_is_smooth_off_root
    (P:Parameters) (ε ρ:ℝ) (e:ε^2=1) (hρ:0<ρ) :
    let b:=outer P
    let R:=b+2*ρ
    let χ:ℝ→ℝ:=actualKNCutRadialBump P ρ hρ
    let q:=fun r=>ε*(radialA P r/radialDelta P r-1)
    let W:=actualOuterNormalizedRadialCorrection χ q R
    ContDiffOn ℝ ∞ W (Ioi b) := by
  intro b R χ q W
  obtain ⟨D,_⟩ := kn_actual_original_signed_cut_clock_global P ε ρ 0 e hρ
  have Cχ : ContDiff ℝ ∞ χ := (kn_actual_cutoff_radial_plateaux P ρ hρ).1
  have A : ContDiff ℝ ∞ (radialA P) := by unfold radialA;fun_prop
  have Δ : ContDiff ℝ ∞ (radialDelta P) := by unfold radialDelta;fun_prop
  have positive (r:ℝ) (h:r∈Ioi b) : radialDelta P r≠0 := by
    obtain ⟨_,p,_,_,_⟩ := kn_original_bl_exterior_positivity_and_radial_cap P r 0
      (show outer P<r from h) le_rfl zero_le_one
    exact p.ne'
  have Q : ContDiffOn ℝ ∞ q (Ioi b) :=
    contDiffOn_const.mul ((A.contDiffOn.div Δ.contDiffOn positive).sub contDiffOn_const)
  have T (r:ℝ) (r0:r∈Ioi b) :
      HasDerivAt W (χ r*q r) r := by
    have E := D r r0
    convert E using 1
    unfold knCutoffRadialTimeCoefficient q
    ring
  exact kn_actual_radial_smooth_primitive_from_its_exact_derivative
    (Ioi b) isOpen_Ioi W (fun r=>χ r*q r) (Cχ.contDiffOn.mul Q) T

theorem kn_actual_level_in_finite_chosen_collar_escapes_opposite_collar
    (P:Parameters) (ε ρ τ₀ B:ℝ) (e: ε=1∨ε= -1) (hρ:0<ρ) :
    let b:=outer P
    let R:=b+2*ρ
    let χ:ℝ→ℝ:=actualKNCutRadialBump P ρ hρ
    let q:=fun r=>ε*(radialA P r/radialDelta P r-1)
    let W:=actualOuterNormalizedRadialCorrection χ q R
    ∃δ>0,∀r∈Ioo b (b+δ),∀τ:ℝ,τ+W r=τ₀→
      B < |τ-ε*originalKNExteriorClockCorrection P r| := by
  intro b R χ q W
  have e2 : ε^2=1 := by rcases e with h|h <;> rw [h] <;> norm_num
  obtain ⟨c,C⟩ := (kn_actual_original_signed_cut_clock_global P ε ρ τ₀ e2 hρ).2.2.2
  obtain ⟨δ,δ0,F⟩ := kn_original_opposite_radial_clocks_separate_bounded_windows P (|c|+ρ) B
  refine ⟨min δ ρ,lt_min δ0 hρ,?_⟩
  intro r h τ w
  have rρ : r∈Ioo b (b+ρ) := ⟨h.1,by linarith only [h.2,min_le_right δ ρ]⟩
  have rδ : r<b+δ := by linarith only [h.2,min_le_left δ ρ]
  have eq := C r rρ τ w
  have ε1 : |ε|=1 := by rcases e with a|a <;> rw [a] <;> norm_num
  have T : |τ+ε*originalKNExteriorClockCorrection P r|≤|c|+ρ := by
    rw [eq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,ε1,one_mul,abs_of_pos (sub_pos.mpr h.1)]
    linarith only [rρ.2]
  by_contra! Opp
  rcases e with E|E
  · rw [E,one_mul] at T Opp
    exact F r h.1 rδ τ T Opp
  · rw [E,neg_one_mul,←sub_eq_add_neg] at T
    rw [E,neg_one_mul,sub_neg_eq_add] at Opp
    have A := F r h.1 rδ (-τ)
    have T' : |-τ+originalKNExteriorClockCorrection P r|≤|c|+ρ := by
      rw [show -τ+originalKNExteriorClockCorrection P r=-(τ-originalKNExteriorClockCorrection P r) by ring,abs_neg]
      exact T
    have O' : |-τ-originalKNExteriorClockCorrection P r|≤B := by
      rw [show -τ-originalKNExteriorClockCorrection P r=-(τ+originalKNExteriorClockCorrection P r) by ring,abs_neg]
      exact Opp
    exact A T' O'

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_radial_smooth_primitive_from_its_exact_derivative
#print axioms EMClassification.KNConverse.kn_actual_original_cut_clock_is_smooth_off_root
#print axioms EMClassification.KNConverse.kn_actual_level_in_finite_chosen_collar_escapes_opposite_collar
