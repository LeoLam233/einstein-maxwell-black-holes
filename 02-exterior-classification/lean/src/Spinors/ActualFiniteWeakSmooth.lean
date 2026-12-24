import integration_tod3.SpinActualWeakSmooth

/-! Finite weak Sobolev smoothing: for actual derivatives through
n+3, the same compact coefficient has a C^n representative.
This is the same normalized convolution and true mixed derivative
argument as the already strict all-orders result, with an exact
finite word budget. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter MeasureTheory SpinCompactness
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 1900000 in
theorem actual_weak_chart_finite_smooth_representative
    (n : ℕ) (U : List (Fin 3)→CubePoint→ℝ)
    (I : ∀ w,w.length≤n+3→Integrable (U w) cubeLebesgue ∧ HasCompactSupport (U w))
    (D : ∀ k w,w.length<n+3→
      TestedWeakDerivative cubeLebesgue ⊤ (cubeCoordinate k) (U w) (U (k::w))) :
    ∃ q : CubePoint→ℝ,ContDiff ℝ n q ∧ q=ᵐ[cubeLebesgue] U [] := by
  let φ := cubeShrinkingBump
  let F := fun w j=>realMollification cubeLebesgue ((φ j).normed cubeLebesgue) (U w)
  have proof (w : List (Fin 3)) :
      ∃ q : CubePoint→ℝ,w.length≤n→
        Continuous q ∧ q=ᵐ[cubeLebesgue] U w ∧ TendstoUniformly (F w) q atTop := by
    by_cases H : w.length≤n
    · have X := actual_weak_chart_continuous_representative cubeShrinkingBump_radius_limit
        cubeShrinkingBump_ratio (U w) (U (0::w)) (U (1::0::w)) (U (2::1::0::w))
        (I w (by omega)).1
        (I (0::w) (by simp only [List.length_cons]; omega)).1
        (I (1::0::w) (by simp only [List.length_cons]; omega)).1
        (I (2::1::0::w) (by simp only [List.length_cons]; omega)).1
        (I w (by omega)).2
        (by simpa only [cubeCoordinate_zero] using D 0 w (by omega))
        (by simpa only [cubeCoordinate_one] using D 1 (0::w) (by simp only [List.length_cons]; omega))
        (by simpa only [cubeCoordinate_two] using D 2 (1::0::w) (by simp only [List.length_cons]; omega))
      obtain ⟨q,qC,qE,qF⟩ := X
      exact ⟨q,fun _=>⟨qC,qE,qF⟩⟩
    · exact ⟨0,fun h=>False.elim (H h)⟩
  choose q R using proof
  have sd (w : List (Fin 3)) (h : w.length≤n) (j : ℕ) : Differentiable ℝ (F w j) :=
    (smooth_cube_mollification (φ j) (U w) (I w (by omega)).1).differentiable (by simp)
  have mc (k : Fin 3) (w : List (Fin 3)) (h : w.length<n) (j : ℕ) :
      chartDirectional (cubeCoordinate k) (F w j)=F (k::w) j :=
    funext (tested_derivative_mollifies _ (I w (by omega)).1 cube_bump_smooth cube_bump_compact
      (D k w (by omega)))
  have dg (w : List (Fin 3)) (h : w.length<n) (x : CubePoint) :
      HasFDerivAt (q w) (cubeCovector (q (0::w) x) (q (1::w) x) (q (2::w) x)) x :=
    cube_uniform_value_and_derivatives (R w h.le).2.2
      (R (0::w) (Nat.succ_le_of_lt h)).2.2
      (R (1::w) (Nat.succ_le_of_lt h)).2.2
      (R (2::w) (Nat.succ_le_of_lt h)).2.2 (sd w h.le)
      (fun j=>by simpa only [cubeCoordinate_zero] using mc 0 w h j)
      (fun j=>by simpa only [cubeCoordinate_one] using mc 1 w h j)
      (fun j=>by simpa only [cubeCoordinate_two] using mc 2 w h j) x
  have N (k : ℕ) : ∀ w : List (Fin 3),w.length+k≤n→ContDiff ℝ k (q w) := by
    induction k with
    | zero => exact fun w h=>contDiff_zero.mpr (R w (by omega)).1
    | succ k IH =>
      intro w h
      have hw : w.length<n := by omega
      rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
      refine ⟨fun x=>(dg w hw x).differentiableAt,by simp,?_⟩
      rw [funext (fun x=>(dg w hw x).fderiv)]
      exact cubeCovector_smooth (IH (0::w) (by simp only [List.length_cons]; omega))
        (IH (1::w) (by simp only [List.length_cons]; omega))
        (IH (2::w) (by simp only [List.length_cons]; omega))
  exact ⟨q [],N n [] (by simp),(R [] (by simp)).2.1⟩

#print axioms actual_weak_chart_finite_smooth_representative
end
end EMClassification.Tod3.SpinWeak
