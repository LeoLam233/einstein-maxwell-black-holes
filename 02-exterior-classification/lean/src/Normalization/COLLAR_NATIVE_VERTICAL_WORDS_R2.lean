import TOD2_NORM_ACTUAL_COLLAR_TWIST_PHYSICAL_GERM_R2

/-! The unscaled transverse direction is exactly the original
third ordinary axis throughout the real collar. Consequently
the repeated transverse scalar derivative costs the original
33 jet, without using a second derivative of the graph height. -/
namespace EMClassification
open Set Filter Function RadialLiftIVP
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4550
set_option maxHeartbeats 3900000
local notation "E" => SpaceModel
local notation "U" => NormTransverseCylinder
local notation "dw" => normTransverseVerticalDirection
local notation "e" => endUnitAxis (2:Ix3)
local notation "D" => normActualOrdinaryPartial

theorem norm_actual_physical_vert_reads_native_at
    (f:E→ℝ) (Z:ℝ) (v:NormPlane→ℝ) (x:U)
    (vr:ContDiffAt ℝ 2 v x.2)
    (fr:DifferentiableAt ℝ f (normPhysicalUnscaledTransverseCollar Z v x)) :
    let J := normPhysicalUnscaledTransverseCollar Z v
    fderiv ℝ (f∘J) x dw=D f e (J x) :=
  (norm_actual_collar_lapse_ordinary_rows f Z v x vr fr 0).1

theorem norm_actual_physical_vertical_word_twice
    (f:E→ℝ) (Z:ℝ) (v:NormPlane→ℝ) (x:U)
    (vr:ContDiff ℝ 2 v)
    (fr:ContDiffAt ℝ 2 f (normPhysicalUnscaledTransverseCollar Z v x))
    (reg:∀ᶠ y in 𝓝 x,DifferentiableAt ℝ f (normPhysicalUnscaledTransverseCollar Z v y)) :
    let J := normPhysicalUnscaledTransverseCollar Z v
    let G := fun y=>fderiv ℝ (f∘J) y dw
    DifferentiableAt ℝ G x ∧ fderiv ℝ G x dw=D (fun y=>D f e y) e (J x) := by
  intro J G
  let f₁ := fun y=>D f e y
  have g : G=ᶠ[𝓝 x] f₁∘J :=
    reg.mono fun y h=>norm_actual_physical_vert_reads_native_at f Z v y vr.contDiffAt h
  have dr : DifferentiableAt ℝ f₁ (J x) := by
    unfold f₁ normActualOrdinaryPartial
    exact (ContinuousLinearMap.apply ℝ ℝ e).differentiableAt.comp (J x)
      ((fr.fderiv_right (m:=1) (by decide)).differentiableAt (by decide))
  have q : DifferentiableAt ℝ J x :=
    (norm_actual_physical_collar_map_is_C2 Z v x vr.contDiffAt).differentiableAt (by decide)
  refine ⟨(dr.comp x q).congr_of_eventuallyEq g,?_⟩
  rw [g.fderiv_eq]
  exact norm_actual_physical_vert_reads_native_at f₁ Z v x vr.contDiffAt dr

end
end EMClassification
#print axioms EMClassification.norm_actual_physical_vert_reads_native_at
#print axioms EMClassification.norm_actual_physical_vertical_word_twice
