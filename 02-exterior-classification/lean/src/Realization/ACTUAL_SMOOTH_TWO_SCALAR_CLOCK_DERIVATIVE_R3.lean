import TOD2_REALIZATION_ACTUAL_WROTE_TANGENT_BY_TRUE_SHORT_CURVE_R4
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_TRANSITION_DIFFERENTIAL_R7

/-! Read a radial correction to an actual manifold clock along
its own short affine curve. This also covers signed-collar clocks
by the same true derivatives. -/
namespace EMClassification.ConverseGlue
open Set Function TopologicalSpace
open scoped ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]

theorem original_two_scalar_clock_reads_actual_manifold_directional_rate
    (f r W:M→ℝ) (w:ℝ→ℝ) (x:M) (u:TVec x) (dw:ℝ)
    (S:∀q,W q=f q+w (r q))
    (F:MDifferentiableAt STModel RModel f x) (R:MDifferentiableAt STModel RModel r x)
    (D:HasDerivAt w dw (r x)) :
    (show ℝ from mfderiv STModel RModel W x u)=
      (show ℝ from mfderiv STModel RModel f x u)+dw*(show ℝ from mfderiv STModel RModel r x u) := by
  obtain ⟨a,A0,Ad,Av⟩:=actual_true_written_affine_curve_realizes_the_same_tangent x u
  have rwE : W=f+w∘r := funext S
  have wD : MDifferentiableAt RModel RModel w (r x):=D.differentiableAt.mdifferentiableAt
  have WD : MDifferentiableAt STModel RModel W x:=by
    rw [rwE]
    exact F.add (wD.comp x R)
  have curve (v:M→ℝ) (V:MDifferentiableAt STModel RModel v x):
      HasDerivAt (v∘a) (show ℝ from mfderiv STModel RModel v x u) 0 := by
    have V0 : MDifferentiableAt STModel RModel v (a 0):=A0.symm ▸ V
    apply (actual_real_scalar_has_true_manifold_directional_derivative_along_same_curve a v Ad V0).congr_deriv
    have e : (show ℝ from mfderiv STModel RModel v (a 0) (mfderiv RModel STModel a 0 (1:ℝ)))=
       (show ℝ from mfderiv STModel RModel v x u):=
      congrArg₂ (fun (z:M) (b:E)=>(show ℝ from mfderiv STModel RModel v z b)) A0 Av
    exact e
  have D0 : HasDerivAt w dw ((r∘a) 0):=by simpa only [Function.comp_apply,A0] using D
  have J := (curve f F).add (D0.comp (0:ℝ) (curve r R))
  have Ecomp : W∘a=(f∘a)+(fun z=>w ((r∘a) z)):=funext (fun z=>S (a z))
  apply (curve W WD).unique
  rw [Ecomp]
  exact J

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_two_scalar_clock_reads_actual_manifold_directional_rate
