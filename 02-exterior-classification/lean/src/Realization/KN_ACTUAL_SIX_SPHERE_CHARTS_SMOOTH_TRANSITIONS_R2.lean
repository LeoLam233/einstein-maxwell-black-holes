import TOD2_REALIZATION_KN_ACTUAL_UNIT_SPHERE_SIX_CHART_COVER_R4

/-! True smooth overlap maps on the six actual global sphere
charts used by both Kerr–Newman sides. Chart reconstruction
is the explicit smooth square root at a nonzero polar axis. -/
namespace EMClassification.KNConverse
open Set Function
open scoped ContDiff
noncomputable section
set_option autoImplicit false

theorem kn_actual_oriented_hemisphere_symm_value
    (s:ℝ) (hs:s=1∨s= -1) (z:ℝ×ℝ) (h:z∈originalPoleDisk) :
    ((knOriginalOrientedHemisphere s hs).symm z).val=knOriginalOrientedSpherePoleValue s z := by
  let C := knOriginalOrientedHemisphere s hs
  let n : KNUnitDirection :=
    ⟨knOriginalOrientedSpherePoleValue s z,kn_actual_oriented_pole_value_on_unit_sphere s hs z h⟩
  have S : s^2=1 := by rcases hs with E|E <;> rw [E] <;> norm_num
  have P : 0<1-z.1^2-(s*z.2)^2 := by
    rw [mul_pow,S,one_mul]
    change z.1^2+z.2^2<1 at h
    linarith only [h]
  have src : n∈C.source := by
    change 0<s*(s*Real.sqrt (1-z.1^2-(s*z.2)^2))
    rw [←mul_assoc,←pow_two,S,one_mul]
    exact Real.sqrt_pos.2 P
  have v : C n=z := by
    apply Prod.ext
    · rfl
    · change s*(s*z.2)=z.2
      rw [←mul_assoc,←pow_two,S,one_mul]
  have E := C.left_inv src
  rw [v] at E
  exact congrArg Subtype.val E

theorem kn_actual_oriented_hemisphere_target_eq
    (s:ℝ) (hs:s=1∨s= -1) :
    (knOriginalOrientedHemisphere s hs).target=originalPoleDisk := rfl

theorem kn_actual_hemisphere_rotation_target_eq (i:Fin 3) (b:Bool) :
    (knActualSphereHemisphereChart i b).target=originalPoleDisk := by
  unfold knActualSphereHemisphereChart
  rw [OpenPartialHomeomorph.trans_target]
  simp only [kn_actual_oriented_hemisphere_target_eq]
  ext z
  simp

theorem kn_actual_sphere_component_transition_smooth
    (i j:Fin 3) (b c:Bool) :
    ContDiffOn ℝ ∞ (fun z:ℝ×ℝ=>knActualSphereHemisphereChart j c
      ((knActualSphereHemisphereChart i b).symm z)) originalPoleDisk := by
  let s : ℝ := if b then 1 else -1
  let t : ℝ := if c then 1 else -1
  let Q := knActualCyclicPoleMove i
  let T := knActualCyclicPoleMove j
  let H := knOriginalOrientedSpherePoleValue s
  have hs : s=1∨s= -1 := by cases b <;> simp [s]
  have sh : s^2=1 := by rcases hs with E|E <;> rw [E] <;> norm_num
  have C (l:Fin 3) : ContDiffOn ℝ ∞ (fun z:ℝ×ℝ=>H z l) originalPoleDisk := by
    intro z hz
    have R : 0<1-z.1^2-(s*z.2)^2 := by
      change z.1^2+z.2^2<1 at hz
      rw [mul_pow,sh,one_mul]
      linarith only [hz]
    fin_cases l
    · exact contDiffAt_fst.contDiffWithinAt
    · exact (contDiffAt_const.mul contDiffAt_snd).contDiffWithinAt
    · change ContDiffWithinAt ℝ ∞ (fun w:ℝ×ℝ=>s*Real.sqrt (1-w.1^2-(s*w.2)^2))
        originalPoleDisk z
      exact (contDiffAt_const.mul (((contDiffAt_const.sub (contDiffAt_fst.pow 2)).sub
        ((contDiffAt_const.mul contDiffAt_snd).pow 2)).sqrt R.ne')).contDiffWithinAt
  let W := fun z:ℝ×ℝ=>(H z (Q.symm (T 0)),t*H z (Q.symm (T 1)))
  have Ws : ContDiffOn ℝ ∞ W originalPoleDisk :=
    (C (Q.symm (T 0))).prodMk (contDiffOn_const.mul (C (Q.symm (T 1))))
  apply Ws.congr
  intro z hz
  have E : ((knActualSphereHemisphereChart i b).symm z).val=fun l=>H z (Q.symm l) := by
    funext l
    change ((knOriginalOrientedHemisphere s hs).symm z).val (Q.symm l)=H z (Q.symm l)
    rw [kn_actual_oriented_hemisphere_symm_value s hs z hz]
  change (((knActualSphereHemisphereChart i b).symm z).val (T 0),
    t*((knActualSphereHemisphereChart i b).symm z).val (T 1))=W z
  rw [E]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_sphere_component_transition_smooth