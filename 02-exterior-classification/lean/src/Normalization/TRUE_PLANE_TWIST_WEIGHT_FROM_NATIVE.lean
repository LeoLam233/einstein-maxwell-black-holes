import TOD2_NORM_TRUE_PLANE_PHYSICAL_STOKES_TWIST_ROW_R2
import TOD2_NORM_PHYSICAL_PLANAR_C_ELL_D_PRICE_R3

/-! Uniform estimate for the original physical twist one-form
on the radial graph. Its components are the native Killing
twist and the genuine slope correction, which is retained. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP Tod4
open scoped Topology ContDiff Matrix
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 4050000
local notation "E" => SpaceModel
local notation "X" => NormPlane
local notation "u" => normTransverseHorizDirection

theorem norm_actual_native_twist_same_planar_form_restriction_decay
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ)
    (Z:ℝ) (z0:0<Z) (v:X→ℝ) (x:X) (vr:ContDiffAt ℝ 2 v x)
    (R K L:ℝ) (l0:0≤L)
    (slope:∀i:Fin 2,|fderiv ℝ v x (normTruePlanarEndpointAxis i)|≤L)
    (phase:let y := normPhysicalUnscaledTransverseCollar Z v (0,x)
      DifferentiableAt ℝ f y ∧ (∀i,DifferentiableAt ℝ (fun z=>b z i) y) ∧
      ∀i:Ix3,|normActualNativeTwistCutWords f b h y i.succ|≤K*R) :
    let P₀ := fun x=>normOriginalNullCollarChartC2 (ContinuousLinearMap.id ℝ E) Z v (0,x)
    let g : Cov2 := fun z=>let y := normNativeOriginalSpatialProjection z
      normOriginalStationaryMetricBlock (f y) (b y) (h y)
    let W := sectionPullOne P₀ (normNativeSourceTwist g 1)
    ‖normSameSectionTwist W x‖≤(1+L)*K*R := by
  intro P₀ g W
  let J := normActualNormalizedCollarNativeMark Z v
  let a : NormTransverseCylinder := (0,x)
  let P := normPhysicalUnscaledTransverseCollar Z v
  let O := normActualNativeTwistCutWords f b h (P a)
  obtain ⟨fr,br,rate⟩ := phase
  have row (i:Fin 2) : W x (normTruePlanarEndpointAxis i)=
      O i.castSucc.succ+fderiv ℝ v x (normTruePlanarEndpointAxis i)*O (2:Ix3).succ := by
    have eqL := norm_actual_native_collar_horizontal_reads_same_plane Z z0 v x vr (normNativeSourceTwist g 1) (normTruePlanarEndpointAxis i)
    rw [eqL]
    exact (norm_actual_true_twist_reads_both_tilted_collar_axes f b h Z v (0,x) vr fr br).2 i
  have p (i:Fin 2) : |W x (normTruePlanarEndpointAxis i)|≤(1+L)*K*R := by
    rw [row]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact ((add_le_add (rate i.castSucc) (mul_le_mul (slope i) (rate 2) (abs_nonneg _) l0))).trans_eq (by ring)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (p 0) (p 1)

theorem norm_true_plane_restricted_fderiv_is_actual_horizontal
    (f:E→ℝ) (Z:ℝ) (v:X→ℝ) (x:X) (vr:ContDiffAt ℝ 2 v x)
    (fr:DifferentiableAt ℝ f (normPhysicalUnscaledTransverseCollar Z v (0,x))) (i:Fin 2) :
    let P := normPhysicalUnscaledTransverseCollar Z v
    let F := fun x:X=>f (P (0,x))
    fderiv ℝ F x (normTruePlanarEndpointAxis i)=fderiv ℝ (f∘P) (0,x) (u i) := by
  intro P F
  let I : X→L[ℝ]NormTransverseCylinder := ContinuousLinearMap.inr ℝ ℝ X
  have fR := fr.comp (0,x) ((norm_actual_physical_collar_map_is_C2 Z v (0,x) vr).differentiableAt (by decide))
  have chain : fderiv ℝ F x=(fderiv ℝ (f∘P) (0,x)).comp I := (fR.hasFDerivAt.comp x I.hasFDerivAt).fderiv
  have eq : I (normTruePlanarEndpointAxis i)=u i := by fin_cases i <;> rfl
  rw [chain,ContinuousLinearMap.comp_apply,eq]

end
end EMClassification
#print axioms EMClassification.norm_actual_native_twist_same_planar_form_restriction_decay
#print axioms EMClassification.norm_true_plane_restricted_fderiv_is_actual_horizontal
