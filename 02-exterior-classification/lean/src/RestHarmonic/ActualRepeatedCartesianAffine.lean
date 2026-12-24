import integration_tod3.RestActualStationaryAnnularTransport

/-! Actual repeated Cartesian derivatives in an open physical
region. The affine scales below are honest changes of the input
to the same fields, not derivative symbols of an abstract state. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restTrueCartesianIterated : List Ix3→(SpaceModel→ℝ)→SpaceModel→ℝ
  | [],f=>f
  | i::is,f=>graphDir (endUnitAxis i) (restTrueCartesianIterated is f)

theorem restTrueCartesianIterated_append_one
    (is : List Ix3) (i : Ix3) (f : SpaceModel→ℝ) :
    restTrueCartesianIterated (is++[i]) f=restTrueCartesianIterated is (graphDir (endUnitAxis i) f) := by
  induction is with
  | nil => rfl
  | cons a is ih => simp only [List.cons_append,restTrueCartesianIterated,ih]

theorem rest_actual_ordinary_direction_smooth_on_open
    (Ω : Set SpaceModel) (O : IsOpen Ω) (f : SpaceModel→ℝ)
    (h : ContDiffOn ℝ ∞ f Ω) (a : Ix3) :
    ContDiffOn ℝ ∞ (graphDir (endUnitAxis a) f) Ω := by
  intro x hx
  have F := ((h x hx).contDiffAt (O.mem_nhds hx)).fderiv_right (m:=∞) (by simp)
  exact ((F.clm_apply contDiffAt_const) :
    ContDiffAt ℝ ∞ (graphDir (endUnitAxis a) f) x).contDiffWithinAt

theorem rest_actual_repeated_Cartesian_smooth_on_open
    (Ω : Set SpaceModel) (O : IsOpen Ω) (f : SpaceModel→ℝ)
    (h : ContDiffOn ℝ ∞ f Ω) (is : List Ix3) :
    ContDiffOn ℝ ∞ (restTrueCartesianIterated is f) Ω := by
  induction is with
  | nil => exact h
  | cons i is ih => exact rest_actual_ordinary_direction_smooth_on_open Ω O _ ih i

theorem rest_actual_repeated_Cartesian_derivative_on_true_affine_germ
    (Ω U : Set SpaceModel) (O : IsOpen Ω) (UO : IsOpen U)
    (f : SpaceModel→ℝ) (h : ContDiffOn ℝ ∞ f Ω) (z : SpaceModel) (ρ : ℝ)
    (Hmap : MapsTo (restScaledAnnularMap z ρ) U Ω) (is : List Ix3)
    (x : SpaceModel) (hx : x∈U) :
    restTrueCartesianIterated is (restUncenteredAnnularScalar f z ρ) x=
      ρ^is.length*restTrueCartesianIterated is f (restScaledAnnularMap z ρ x) := by
  induction is generalizing x with
  | nil => simp [restTrueCartesianIterated,restUncenteredAnnularScalar]
  | cons i is ih =>
    let φ := restScaledAnnularMap z ρ
    let G := restTrueCartesianIterated is f
    have H : restTrueCartesianIterated is (restUncenteredAnnularScalar f z ρ)=ᶠ[𝓝 x]
        (fun y=>ρ^is.length*restUncenteredAnnularScalar G z ρ y) :=
      (UO.eventually_mem hx).mono (fun y hy=>ih y hy)
    have gC : ContDiffOn ℝ ∞ G Ω := rest_actual_repeated_Cartesian_smooth_on_open Ω O f h is
    have gD : DifferentiableAt ℝ G (φ x) :=
      ((gC (φ x) (Hmap hx)).contDiffAt (O.mem_nhds (Hmap hx))).differentiableAt (by simp)
    have gD' := gD.hasFDerivAt.comp x (rest_actual_scaled_annular_map_hasFDerivAt z x ρ)
    have dd : DifferentiableAt ℝ (restUncenteredAnnularScalar G z ρ) x := gD'.differentiableAt
    change graphDir (endUnitAxis i) (restTrueCartesianIterated is (restUncenteredAnnularScalar f z ρ)) x=
      ρ^(is.length+1)*graphDir (endUnitAxis i) G (φ x)
    unfold graphDir
    rw [H.fderiv_eq,(dd.hasFDerivAt.const_mul (ρ^is.length)).fderiv,smul_apply,smul_eq_mul]
    change ρ^is.length*graphDir (endUnitAxis i) (restUncenteredAnnularScalar G z ρ) x=_
    rw [rest_actual_uncentered_annular_direction G z x (endUnitAxis i) ρ gD,pow_succ]
    change ρ^is.length*(ρ*graphDir (endUnitAxis i) G (φ x))=(ρ^is.length*ρ)*graphDir (endUnitAxis i) G (φ x)
    ring

#print axioms restTrueCartesianIterated_append_one
#print axioms rest_actual_repeated_Cartesian_smooth_on_open
#print axioms rest_actual_repeated_Cartesian_derivative_on_true_affine_germ
end
end EMClassification.Tod3.RestHarmonic
