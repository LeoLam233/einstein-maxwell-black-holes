import integration_tod3.RecoveryActualRoundExteriorDevelopment
import integration_tod3.RecoveryActualRoundConePolar
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! One actual whole round cylinder for the same physical
developing homeomorphism. The logarithmic coordinate returned
by the global chart equals the original ℓ, and the spherical
coordinate is the same actual normalized direction whose Gram
metric was computed on real germs. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

def actualRecoveryLogRadiusInterval (r₀ : ℝ) : Set ℝ :=
  {s|r₀ < Real.exp s}

theorem actual_recovery_round_log_two_ranges :
    actualRecoveryLogRadiusInterval 0=univ ∧ actualRecoveryLogRadiusInterval 1=Ioi 0 := by
  constructor
  · ext s
    exact iff_of_true (Real.exp_pos s) (mem_univ s)
  · ext s
    change 1<Real.exp s ↔ 0<s
    rw [←Real.exp_zero,Real.exp_lt_exp]

def actualRecoveryRoundPolarHomeomorph (c : SpaceModel) (r₀ : ℝ) (r0 : 0≤r₀) :
    actualRecoveryRadialExterior c r₀ ≃ₜ actualRecoveryLogRadiusInterval r₀×GraphUnitSphere := by
  let K := actualRecoveryRadialExterior c r₀
  let J := actualRecoveryLogRadiusInterval r₀
  let r : K→ℝ := fun y=>dist y.val c
  have rpos (y : K) : 0<r y := r0.trans_lt y.property
  let u : K→SpaceModel := fun y=>Real.exp (-Real.log (r y)) • (y.val-c)
  have rp (y : K) : Real.log (r y)∈J := by
    change r₀ < Real.exp (Real.log (r y))
    rw [Real.exp_log (rpos y)]
    exact y.property
  have ur (y : K) : u y∈GraphUnitSphere := by
    change dist (u y) 0=1
    rw [dist_zero_right]
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_neg,
      Real.exp_log (rpos y),←dist_eq_norm]
    exact inv_mul_cancel₀ (rpos y).ne'
  let F : K→J×GraphUnitSphere := fun y=> (⟨Real.log (r y),rp y⟩,⟨u y,ur y⟩)
  let G : J×GraphUnitSphere→K := fun p=>⟨c+Real.exp p.1.val • p.2.val,by
    change r₀ < dist (actualMPGreenSpherePoint c (Real.exp p.1.val) p.2) c
    rw [actual_MP_sphere_ray_dist,abs_of_pos (Real.exp_pos _)]
    exact p.1.property⟩
  have rc : Continuous r := continuous_subtype_val.dist continuous_const
  have logc : Continuous (fun y : K=>Real.log (r y)) :=
    continuous_iff_continuousAt.mpr (fun y=>(Real.continuousAt_log (rpos y).ne').comp rc.continuousAt)
  have uc : Continuous u :=
    (Real.continuous_exp.comp logc.neg).smul (continuous_subtype_val.sub continuous_const)
  have fc : Continuous F := (logc.subtype_mk _).prodMk (uc.subtype_mk _)
  have gc : Continuous G := (continuous_const.add
    ((Real.continuous_exp.comp (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  refine ⟨⟨F,G,?_ ,?_⟩,fc,gc⟩
  · intro y
    apply Subtype.ext
    change c+Real.exp (Real.log (r y)) • (Real.exp (-Real.log (r y)) • (y.val-c))=y.val
    rw [smul_smul,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
    abel
  · intro p
    have d : r (G p)=Real.exp p.1.val :=
      (actual_MP_sphere_ray_dist c (Real.exp p.1.val) p.2).trans (abs_of_pos (Real.exp_pos _))
    apply Prod.ext
    · apply Subtype.ext
      change Real.log (r (G p))=p.1.val
      rw [d,Real.log_exp]
    · apply Subtype.ext
      change Real.exp (-Real.log (r (G p))) • ((c+Real.exp p.1.val • p.2.val)-c)=p.2.val
      rw [d,Real.log_exp,add_sub_cancel_left,smul_smul,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]

theorem actual_recovery_one_global_round_product_same_coordinates
    {M : Type*} [TopologicalSpace M]
    (Y : M→SpaceModel) (ℓ : M→ℝ) (c : SpaceModel) (r₀ : ℝ) (r0 : 0≤r₀)
    (E : M≃ₜ actualRecoveryRadialExterior c r₀)
    (same : ∀ x,(E x).val=Y x)
    (radius : ∀ x,dist (Y x) c=Real.exp (ℓ x)) :
    ∃ P : M≃ₜ actualRecoveryLogRadiusInterval r₀×GraphUnitSphere,
      ∀ x,(P x).1.val=ℓ x ∧
        (P x).2.val=Real.exp (-ℓ x) • (Y x-c) := by
  refine ⟨E.trans (actualRecoveryRoundPolarHomeomorph c r₀ r0),fun x=>?_⟩
  change Real.log (dist ((E x).val) c)=ℓ x ∧
    Real.exp (-Real.log (dist ((E x).val) c)) • ((E x).val-c)=Real.exp (-ℓ x) • (Y x-c)
  rw [same,radius,Real.log_exp]
  exact ⟨rfl,rfl⟩

#print axioms actual_recovery_round_log_two_ranges
#print axioms actualRecoveryRoundPolarHomeomorph
#print axioms actual_recovery_one_global_round_product_same_coordinates
end
end EMClassification.Tod3.Recovery
