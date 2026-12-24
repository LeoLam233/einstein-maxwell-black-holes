import TOD2_NORM_HARMONIC_ACTUAL_ANCHOR_TRANSLATION_R2
import TOD2_NORM_HARMONIC_ANCHORED_FAR_TAIL_EXACT_LAPLACIAN_R9

/-! The same anchored correction can be differentiated twice on the
source-free part of every moving core. The raw radius is used only for
domination; the result still reads the actual translated source. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem norm_actual_Harmonic_receiving_tail_has_axis_derivatives
    (w:SpaceModel→ℝ) (x z:SpaceModel) (R δ A:ℝ) (R0:0<R)
    (δ0:0<δ) (δ1:δ<1) (A0:0≤A) (Z:‖z‖<R/4)
    (Wm:Measurable w) (W:∀y,|w y|≤A*normHarmonicRadius y^(-(1+δ)))
    (zero:∀y,‖y‖≤R→w (x+y)=0) (i j:Ix3) :
    let S : Set SpaceModel := {y|R<‖y‖}
    let K := normActualHarmonicAnchoredNewton w
    HasDerivAt (fun t:ℝ=>K ((x+z)+t • endUnitAxis i))
      (∫ y,S.indicator (fun p=>graphNewtonGradient (z-p) i*w (x+p)) y) 0 ∧
    HasDerivAt (fun t:ℝ=>normActualScalarAxisDir i K ((x+z)+t • endUnitAxis j))
      (∫ y,S.indicator (fun p=>graphNewtonHessian (z-p) i j*w (x+p)) y) 0 := by
  let S : Set SpaceModel := {y|R<‖y‖}
  let K := normActualHarmonicAnchoredNewton w
  let w' := fun y=>w (x+y)
  let D := normActualHarmonicAnchoredDistant R w'
  let C := A*normHarmonicRadius x^(1+δ)
  have C0 : 0≤C := by
    unfold C
    exact mul_nonneg A0 (Real.rpow_nonneg (norm_harmonic_radius_positive x).le _)
  have Wraw (y:SpaceModel) (Y:y≠0) : |w y|≤A*‖y‖^(-1-δ) := by
    have U : ‖y‖≤normHarmonicRadius y := by unfold normHarmonicRadius;linarith
    rw [show -1-δ= -(1+δ) by ring]
    exact (W y).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr Y) U (by linarith only [δ0])) A0)
  have I (y:SpaceModel) : Integrable (fun u=>normActualHarmonicAnchoredKernel y u*w u) volume :=
    (norm_actual_harmonic_anchored_Newton_absolute_budget w δ A δ0 δ1 A0 Wm Wraw y).1
  have W' : Measurable w' := Wm.comp (measurable_const.add measurable_id)
  have H (y:SpaceModel) (Y:R<‖y‖) : |w' y|≤C*‖y‖^(-1-δ) := by
    have t := norm_actual_harmonic_weighted_translated_power w (1+δ) A (by linarith only [δ0]) A0
      x y (norm_pos_iff.mp (R0.trans Y)) W
    simpa only [w',C,show -1-δ= -(1+δ) by ring] using t
  have E : normActualHarmonicAnchoredNewton w'=D := by
    funext p
    unfold normActualHarmonicAnchoredNewton D normActualHarmonicAnchoredDistant
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    by_cases Y:R<‖y‖
    · rw [indicator_of_mem (show y∈S from Y)]
    · rw [indicator_of_notMem (show y∉S from Y)]
      simp only [w',zero y (le_of_not_gt Y),mul_zero]
  have Eq (v:SpaceModel) : K (x+v)=K x+D v := by
    have e := norm_actual_Harmonic_same_anchored_integral_translate w x v (I (x+v)) (I x)
    rw [E] at e
    change K (x+v)-K x=D v at e
    linarith only [e]
  let G := fun v:SpaceModel=>∫ y,S.indicator (fun p=>graphNewtonGradient (v-p) i*w' p) y
  have G1 (v:SpaceModel) (V:‖v‖<R/4) :
      HasDerivAt (fun t:ℝ=>K ((x+v)+t • endUnitAxis i)) (G v) 0 := by
    have L := norm_actual_harmonic_far_integral_first_axis_derivative w' v i R δ C R0 V.le δ0 C0 W' H
    have Q : (fun t:ℝ=>K ((x+v)+t • endUnitAxis i))=
        (fun t:ℝ=>K x+D (v+t • endUnitAxis i)) := by
      funext t
      rw [add_assoc,Eq]
    exact (L.const_add (K x)).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq Q)
  refine ⟨G1 z Z,?_⟩
  let V := {t:ℝ|‖z+t • endUnitAxis j‖<R/4}
  have Vo : IsOpen V := isOpen_lt (continuous_norm.comp (by fun_prop)) continuous_const
  have V0 : (0:ℝ)∈V := by simpa only [V,mem_ofPred_eq,zero_smul,add_zero] using Z
  have eq : (fun t:ℝ=>normActualScalarAxisDir i K ((x+z)+t • endUnitAxis j))=ᶠ[𝓝 0]
      (fun t:ℝ=>G (z+t • endUnitAxis j)) := by
    filter_upwards [Vo.mem_nhds V0] with t ht
    rw [add_assoc]
    exact (G1 _ ht).deriv
  have L := norm_actual_harmonic_far_integral_second_axis_derivative w' z i j R δ C R0 Z.le δ0 C0 W' H
  exact L.congr_of_eventuallyEq eq

end
end EMClassification
#print axioms EMClassification.norm_actual_Harmonic_receiving_tail_has_axis_derivatives
