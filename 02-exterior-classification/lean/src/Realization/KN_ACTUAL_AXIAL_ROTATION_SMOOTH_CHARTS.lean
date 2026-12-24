import TOD2_REALIZATION_KN_ACTUAL_UNIT_SPHERE_MANIFOLD_R2

/-! Smoothness of the true axial rotation in every pair of global
sphere charts, including a moving point at either polar axis. -/
namespace EMClassification.KNConverse
open Set Function
open scoped ContDiff
noncomputable section
set_option autoImplicit false

theorem kn_actual_inverse_sphere_chart_component_smooth
    (i:Fin 3) (b:Bool) (l:Fin 3) :
    ContDiffOn ℝ ∞ (fun z:ℝ×ℝ=>((knActualSphereHemisphereChart i b).symm z).val l)
      originalPoleDisk := by
  let s : ℝ := if b then 1 else -1
  let Q := knActualCyclicPoleMove i
  let H := knOriginalOrientedSpherePoleValue s
  have hs : s=1∨s= -1 := by cases b <;> simp [s]
  have sh : s^2=1 := by rcases hs with E|E <;> rw [E] <;> norm_num
  have C (j:Fin 3) : ContDiffOn ℝ ∞ (fun z:ℝ×ℝ=>H z j) originalPoleDisk := by
    intro z hz
    have R : 0<1-z.1^2-(s*z.2)^2 := by
      change z.1^2+z.2^2<1 at hz
      rw [mul_pow,sh,one_mul]
      linarith only [hz]
    fin_cases j
    · exact contDiffAt_fst.contDiffWithinAt
    · exact (contDiffAt_const.mul contDiffAt_snd).contDiffWithinAt
    · change ContDiffWithinAt ℝ ∞ (fun w:ℝ×ℝ=>s*Real.sqrt (1-w.1^2-(s*w.2)^2))
        originalPoleDisk z
      exact (contDiffAt_const.mul (((contDiffAt_const.sub (contDiffAt_fst.pow 2)).sub
        ((contDiffAt_const.mul contDiffAt_snd).pow 2)).sqrt R.ne')).contDiffWithinAt
  apply (C (Q.symm l)).congr
  intro z hz
  change ((knOriginalOrientedHemisphere s hs).symm z).val (Q.symm l)=H z (Q.symm l)
  rw [kn_actual_oriented_hemisphere_symm_value s hs z hz]

theorem kn_actual_axial_rotation_preserves_written_smoothness
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S:Set E)
    (a:E→ℝ) (y:E→ℝ×ℝ) (A:ContDiffOn ℝ ∞ a S) (Y:ContDiffOn ℝ ∞ y S)
    (disk:MapsTo y S originalPoleDisk) (i j:Fin 3) (b c:Bool) :
    ContDiffOn ℝ ∞
      (fun x=>knActualSphereHemisphereChart j c
        (knRotateUnitDirection (a x) ((knActualSphereHemisphereChart i b).symm (y x)))) S := by
  let n := fun x=>((knActualSphereHemisphereChart i b).symm (y x)).val
  let t : ℝ := if c then 1 else -1
  let K := knActualCyclicPoleMove j
  have N (l:Fin 3) : ContDiffOn ℝ ∞ (fun x=>n x l) S :=
    (kn_actual_inverse_sphere_chart_component_smooth i b l).comp Y disk
  let m := fun x=>knActualAxialRotation (a x) (n x)
  have Q (l:Fin 3) : ContDiffOn ℝ ∞ (fun x=>m x l) S := by
    fin_cases l
    · exact ((Real.contDiff_cos.comp_contDiffOn A).mul (N 0)).sub
        ((Real.contDiff_sin.comp_contDiffOn A).mul (N 1))
    · exact ((Real.contDiff_sin.comp_contDiffOn A).mul (N 0)).add
        ((Real.contDiff_cos.comp_contDiffOn A).mul (N 1))
    · exact N 2
  change ContDiffOn ℝ ∞ (fun x=>(m x (K 0),t*m x (K 1))) S
  exact (Q (K 0)).prodMk (contDiffOn_const.mul (Q (K 1)))

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_inverse_sphere_chart_component_smooth
#print axioms EMClassification.KNConverse.kn_actual_axial_rotation_preserves_written_smoothness
