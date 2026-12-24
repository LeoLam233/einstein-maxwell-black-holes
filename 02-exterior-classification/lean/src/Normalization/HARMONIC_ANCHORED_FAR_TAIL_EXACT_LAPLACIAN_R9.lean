import TOD2_NORM_HARMONIC_NEWTON_ACTUAL_TAIL_HESSIAN_DIFFERENTIATION_R7

/-! The anchored distant Newton integral itself has zero Euclidean
Laplacian in its source-free interior. Both derivatives are
of the same actual integral, with diagonal Hessian trace zero. -/
namespace EMClassification
open Set Filter MeasureTheory Metric
open Tod4 Tod3.RestNewton
open scoped ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

def normActualHarmonicAnchoredDistant
    (R:ℝ) (f:SpaceModel→ℝ) (x:SpaceModel) : ℝ :=
  ∫ y,(({y:SpaceModel|R<‖y‖}:Set SpaceModel).indicator
    (fun z=>normActualHarmonicAnchoredKernel x z*f z)) y

def normActualScalarAxisDir (i:Ix3) (f:SpaceModel→ℝ) (x:SpaceModel) : ℝ :=
  deriv (fun t:ℝ=>f (x+t • endUnitAxis i)) 0

theorem norm_actual_harmonic_far_laplacian_zero
    (f:SpaceModel→ℝ) (x:SpaceModel) (R δ C:ℝ)
    (Rp:0<R) (RX:‖x‖<R/4) (D0:0<δ) (C0:0≤C)
    (Fm:Measurable f) (H:∀ y,R<‖y‖→|f y|≤C*‖y‖^(-1-δ)) :
    (∑ i:Ix3,normActualScalarAxisDir i
      (normActualScalarAxisDir i (normActualHarmonicAnchoredDistant R f)) x)=0 := by
  let S : Set SpaceModel := {y|R<‖y‖}
  let F := normActualHarmonicAnchoredDistant R f
  let G (i:Ix3) (p:SpaceModel) := ∫ y,S.indicator (fun z=>graphNewtonGradient (p-z) i*f z) y
  let J (i:Ix3) (y:SpaceModel) := S.indicator (fun z=>graphNewtonHessian (x-z) i i*f z) y
  have D (i:Ix3) (p:SpaceModel) (P:‖p‖≤R/4) : normActualScalarAxisDir i F p=G i p :=
    (norm_actual_harmonic_far_integral_first_axis_derivative f p i R δ C Rp P D0 C0 Fm H).deriv
  have T (i:Ix3) : normActualScalarAxisDir i (normActualScalarAxisDir i F) x = ∫ y,J i y := by
    have E : (fun t:ℝ=>normActualScalarAxisDir i F (x+t • endUnitAxis i)) =ᶠ[𝓝 0]
        (fun t:ℝ=>G i (x+t • endUnitAxis i)) := by
      let U : Set ℝ := {t|‖x+t • endUnitAxis i‖<R/4}
      have o : IsOpen U := by
        apply isOpen_lt _ continuous_const
        fun_prop
      have z : (0:ℝ)∈U := by simpa [U] using RX
      exact Filter.Eventually.mono (o.mem_nhds z) (fun t ht=>D i _ (le_of_lt ht))
    have L := norm_actual_harmonic_far_integral_second_axis_derivative f x i i R δ C Rp
      RX.le D0 C0 Fm H
    exact (L.congr_of_eventuallyEq E).deriv
  have Z (y:SpaceModel) : (∑ i:Ix3,J i y)=0 := by
    by_cases Y:y∈S
    · have N : x-y≠0 := by
        intro E
        have T := sub_eq_zero.mp E
        rw [T] at RX
        change R<‖y‖ at Y
        linarith
      simp only [J,indicator_of_mem Y]
      rw [←Finset.sum_mul,graphNewtonHessian_trace_off_center _ N,zero_mul]
    · simp only [J,indicator_of_notMem Y,Finset.sum_const_zero]
  have I (i:Ix3) : Integrable (J i) volume := by
    unfold J
    have BI := (actual_rest_true_radial_power_tail_integrable R (-4-δ) Rp (by linarith)).1.const_mul
      (32*graphNewtonScale*C)
    let Q := fun y:SpaceModel=>(32*graphNewtonScale*C)*actualRestRadialTail R (-4-δ) ‖y‖
    let P (k:Ix3) : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) k
    have pm (k:Ix3) : Measurable (fun z:SpaceModel=>z k) := (P k).continuous.measurable
    have powm (k:ℕ) : Measurable (fun z:SpaceModel=>(graphNewtonQ z)^(-(k:ℝ)/2:ℝ)) := by
      have E : (fun z:SpaceModel=>(graphNewtonQ z)^(-(k:ℝ)/2:ℝ))=
          (fun z:SpaceModel=>(‖z‖^k)⁻¹) := by
        funext z
        rw [actualNewton_q_rpow_length,show (2:ℝ)*(-(k:ℝ)/2)= -(k:ℝ) by ring,
          Real.rpow_neg (norm_nonneg z)]
        exact congrArg (fun q:ℝ=>q⁻¹) (Real.rpow_natCast ‖z‖ k)
      rw [E]
      exact (measurable_norm.pow_const _).inv
    have g3 : Measurable (fun z:SpaceModel=>(graphNewtonQ z)^(-(3/2):ℝ)) := by
      convert powm 3 using 1
      norm_num
    have g5 : Measurable (fun z:SpaceModel=>(graphNewtonQ z)^(-(5/2):ℝ)) := by
      convert powm 5 using 1
      norm_num
    have HM : Measurable (fun z:SpaceModel=>graphNewtonHessian z i i) := by
      unfold graphNewtonHessian
      exact measurable_const.mul ((g3.mul measurable_const).sub
        (((measurable_const.mul g5).mul (pm i)).mul (pm i)))
    apply BI.mono' (((HM.comp (measurable_const.sub measurable_id)).mul Fm).indicator
      (measurableSet_lt measurable_const measurable_norm)).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro y
    change ‖S.indicator (fun z=>graphNewtonHessian (x-z) i i*f z) y‖≤Q y
    by_cases Y:y∈S
    · have yp : 0<‖y‖ := Rp.trans Y
      rw [indicator_of_mem Y,Real.norm_eq_abs,abs_mul,
        show Q y=(32*graphNewtonScale*C)*‖y‖^(-4-δ) from congrArg
          (fun q:ℝ=>(32*graphNewtonScale*C)*q) (indicator_of_mem (show ‖y‖∈Ioi R from Y) _)]
      calc
        _≤(32*graphNewtonScale*‖y‖^(-3:ℝ))*(C*‖y‖^(-1-δ)) :=
          mul_le_mul (norm_actual_harmonic_hessian_kernel_far_point x y i i yp
            (by change R<‖y‖ at Y;linarith only [RX,Rp,Y])) (H y Y) (abs_nonneg _)
            (by unfold graphNewtonScale;positivity)
        _=_ := by
          rw [←show (-3:ℝ)+(-1-δ)= -4-δ by ring,Real.rpow_add yp]
          ring
    · have Qz : Q y=0 := by
        dsimp [Q,actualRestRadialTail]
        rw [indicator_of_notMem (show ‖y‖∉Ioi R from Y),mul_zero]
      rw [indicator_of_notMem Y,norm_zero,Qz]
  calc
    _=(∑ i:Ix3,∫ y,J i y) := Finset.sum_congr rfl (fun i _=>T i)
    _=(∫ y,∑ i:Ix3,J i y) := (integral_finsetSum _ (fun i _=>I i)).symm
    _=0 := by simp only [Z,integral_zero]

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_far_laplacian_zero
