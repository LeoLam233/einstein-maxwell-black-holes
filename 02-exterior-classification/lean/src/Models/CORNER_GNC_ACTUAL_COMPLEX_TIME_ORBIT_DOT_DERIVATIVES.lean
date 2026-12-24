import TOD2_CORNER_GNC_ACTUAL_MAXWELL_DOT_HELICITY_R3
import TOD2_CORNER_GNC_ACTUAL_FIXED_STAR_PERIODIC_RAW_MAXWELL
import TOD2_CORNER_GNC_ACTUAL_PERIODIC_GAMMA_ONE_MORE_JET_R3

/-! Feed the actual time-orbit Taylor words, not arbitrary ODE
variables, into the physical periodic Maxwell cancellation. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryPrimitive
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def gncActualComplexRadialWord (n:ℕ) (Z:SpaceTimeModel→Fin 2→ℂ) (x:SpaceTimeModel) (i:Fin 2) : ℂ :=
  ⟨gncActualRealRadialWord n (fun z=>(Z z i).re) x,
    gncActualRealRadialWord n (fun z=>(Z z i).im) x⟩

theorem gnc_actual_real_time_axis_derivative
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O) (F:ContDiffOn ℝ ∞ f O)
    (x:SpaceTimeModel) (t:ℝ) (X:x+t • eAxis 0∈O) :
    HasDerivAt (fun y:ℝ=>f (x+y • eAxis 0)) (gncActualTimePartial f (x+t • eAxis 0)) t := by
  have B : HasDerivAt (fun y:ℝ=>x+y • eAxis 0) (eAxis 0) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (eAxis (0:Ix4))).const_add x)
  exact ((F.contDiffAt (o.mem_nhds X)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t B

theorem gnc_actual_HasDerivAt_complex_from_two_real
    (f g:ℝ→ℝ) (a b t:ℝ) (F:HasDerivAt f a t) (G:HasDerivAt g b t) :
    HasDerivAt (fun s:ℝ=>(⟨f s,g s⟩:ℂ)) (⟨a,b⟩:ℂ) t := by
  have Hf := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t F
  have Hg := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t G
  have H := Hf.add (Hg.mul_const Complex.I)
  have Ea : ((a:ℂ)+(b:ℂ)*Complex.I)=⟨a,b⟩ := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have E : (fun s:ℝ=>(f s:ℂ)+(g s:ℂ)*Complex.I)=(fun s:ℝ=>(⟨f s,g s⟩:ℂ)) := by
    funext s
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  change HasDerivAt (fun s:ℝ=>(f s:ℂ)+(g s:ℂ)*Complex.I) ((a:ℂ)+(b:ℂ)*Complex.I) t at H
  rwa [E,Ea] at H

theorem gnc_actual_complex_radial_word_has_periodic_time_axis_derivative
    (O:Set SpaceTimeModel) (o:IsOpen O) (Z:SpaceTimeModel→Fin 2→ℂ)
    (S:∀ i,ContDiffOn ℝ ∞ (fun z=>(Z z i).re) O ∧ ContDiffOn ℝ ∞ (fun z=>(Z z i).im) O)
    (n:ℕ) (x:SpaceTimeModel) (t:ℝ) (X:x+t • eAxis 0∈O) (i:Fin 2) :
    HasDerivAt (fun s:ℝ=>gncActualComplexRadialWord n Z (x+s • eAxis 0) i)
      (gncActualComplexDotJet n Z (x+t • eAxis 0) i) t := by
  have R := gnc_actual_real_time_axis_derivative _ O o
    (gnc_actual_radial_word_smoothOn _ O o (S i).1 n) x t X
  have I := gnc_actual_real_time_axis_derivative _ O o
    (gnc_actual_radial_word_smoothOn _ O o (S i).2 n) x t X
  have Er := gnc_actual_radial_word_commutes_with_coordinate_derivative _ O o (S i).1 n 0 X
  have Ei := gnc_actual_radial_word_commutes_with_coordinate_derivative _ O o (S i).2 n 0 X
  change gncActualTimePartial (gncActualRealRadialWord n (fun z=>(Z z i).re)) (x+t • eAxis 0)=
    gncActualDotJet n (fun z=>(Z z i).re) (x+t • eAxis 0) at Er
  change gncActualTimePartial (gncActualRealRadialWord n (fun z=>(Z z i).im)) (x+t • eAxis 0)=
    gncActualDotJet n (fun z=>(Z z i).im) (x+t • eAxis 0) at Ei
  rw [Er] at R
  rw [Ei] at I
  exact gnc_actual_HasDerivAt_complex_from_two_real _ _ _ _ t R I

theorem gnc_actual_complex_dot_jet_has_time_axis_derivative
    (O:Set SpaceTimeModel) (o:IsOpen O) (Z:SpaceTimeModel→Fin 2→ℂ)
    (S:∀ i,ContDiffOn ℝ ∞ (fun z=>(Z z i).re) O ∧ ContDiffOn ℝ ∞ (fun z=>(Z z i).im) O)
    (n:ℕ) (x:SpaceTimeModel) (t:ℝ) (X:x+t • eAxis 0∈O) (i:Fin 2) :
    HasDerivAt (fun s:ℝ=>gncActualComplexDotJet n Z (x+s • eAxis 0) i)
      (⟨gncActualTimePartial (gncActualDotJet n (fun z=>(Z z i).re)) (x+t • eAxis 0),
        gncActualTimePartial (gncActualDotJet n (fun z=>(Z z i).im)) (x+t • eAxis 0)⟩:ℂ) t := by
  have R := gnc_actual_real_time_axis_derivative _ O o
    (gnc_actual_radial_word_smoothOn _ O o (gnc_actual_smooth_partial_on_open _ O o (S i).1 0) n) x t X
  have I := gnc_actual_real_time_axis_derivative _ O o
    (gnc_actual_radial_word_smoothOn _ O o (gnc_actual_smooth_partial_on_open _ O o (S i).2 0) n) x t X
  exact gnc_actual_HasDerivAt_complex_from_two_real _ _ _ _ t R I

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_complex_radial_word_has_periodic_time_axis_derivative
#print axioms EMClassification.WedgeEdge.gnc_actual_complex_dot_jet_has_time_axis_derivative
