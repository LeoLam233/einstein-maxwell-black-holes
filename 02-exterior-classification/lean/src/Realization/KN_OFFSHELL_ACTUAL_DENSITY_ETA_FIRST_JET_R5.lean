import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_POTENTIAL_FIRST_JET_R9
import integration_tod3.StationaryPhysicalThetaReality

/-! Genuine first-jet of Dη, with D=U times its conjugate.
This primitive supplies both the original Komar gauge and the chosen
regular s=0 primitive in the same written chart. -/
namespace EMClassification.KNConverse
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
noncomputable section
set_option autoImplicit false

def knWrittenComplexDensity (a:ℝ) (y:SpaceTimeModel) : ℂ :=
  knWrittenComplexU a y*star (knWrittenComplexU a y)

def knWrittenDensityEta (a:ℝ) (y:SpaceTimeModel) (j:KIx) : ℂ :=
  knWrittenComplexDensity a y*knWrittenEta a j y

def knWrittenArgumentSlot (a:ℝ) (i:KIx) : ℂ :=
  knCot 1 i-Complex.I*(a:ℂ)*knCot 2 i

theorem kn_actual_written_density_value
    (a:ℝ) (y:SpaceTimeModel) (r0:0<axisRead 1 y) :
    knWrittenComplexDensity a y=(knNormalizedDensity (axisRead 1 y) a (-axisRead 2 y):ℂ) := by
  unfold knWrittenComplexDensity
  have C : knWrittenComplexU a y*star (knWrittenComplexU a y)=
      (Complex.normSq (knWrittenComplexU a y):ℂ) := Complex.mul_conj _
  rw [C,kn_actual_written_positive_oriented_U_read,
    (kn_offshell_original_inverse_and_density (axisRead 1 y) a (-axisRead 2 y) r0).2.2.1]

theorem kn_actual_written_density_dSlot
    (a:ℝ) (y:SpaceTimeModel) (r0:0<axisRead 1 y) (i:KIx) :
    DifferentiableAt ℝ (knWrittenComplexDensity a) y ∧
      dSlot (knWrittenComplexDensity a) y i=
        -knWrittenComplexDensity a y*
          (knWrittenComplexU a y*knWrittenArgumentSlot a i+
            star (knWrittenComplexU a y*knWrittenArgumentSlot a i)) := by
  let U := knWrittenComplexU a
  let V := fun x=>star (U x)
  obtain ⟨Ud,Uj⟩ := kn_actual_written_Complex_U_dSlot a y r0 i
  have Vd : DifferentiableAt ℝ V y :=
    Complex.conjLIE.toContinuousLinearMap.differentiableAt.comp y Ud
  refine ⟨Ud.mul Vd,?_⟩
  have Vj : dSlot V y i=star (dSlot U y i) := actual_dSlot_star U y i Ud
  unfold knWrittenComplexDensity
  change dSlot (fun x=>U x*V x) y i=_
  rw [dSlot_mul i Ud Vd,Vj,Uj]
  unfold knWrittenArgumentSlot
  simp only [star_neg,star_mul,star_pow]
  unfold V U
  ring

theorem kn_actual_written_density_eta_first
    (a:ℝ) (y:SpaceTimeModel) (r0:0<axisRead 1 y) (i j:KIx) :
    DifferentiableAt ℝ (fun x=>knWrittenDensityEta a x j) y ∧
      dSlot (fun x=>knWrittenDensityEta a x j) y i=
      -knWrittenComplexDensity a y*
          (knWrittenComplexU a y*knWrittenArgumentSlot a i+
            star (knWrittenComplexU a y*knWrittenArgumentSlot a i))*knWrittenEta a j y+
        knWrittenComplexDensity a y*(-2*(a:ℂ)*knWrittenAngularX y*knCot 2 i*knCot 3 j) := by
  obtain ⟨D,J⟩ := kn_actual_written_density_dSlot a y r0 i
  have V : DifferentiableAt ℝ (knWrittenEta a j) y := by unfold knWrittenEta;fun_prop
  refine ⟨D.mul V,?_⟩
  unfold knWrittenDensityEta
  rw [dSlot_mul i D V,J,kn_actual_written_eta_dSlot]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_written_density_value
#print axioms EMClassification.KNConverse.kn_actual_written_density_dSlot
#print axioms EMClassification.KNConverse.kn_actual_written_density_eta_first
