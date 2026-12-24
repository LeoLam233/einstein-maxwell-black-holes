import TOD2_NORM_HARMONIC_ANCHORED_FAR_TAIL_EXACT_LAPLACIAN_R9
import TOD2_NORM_HARMONIC_ANCHORED_NEWTON_LOCAL_SPLIT_R4

/-! Classical local Laplacian of the ORIGINAL anchored Newton
correction: same cutoff core plus same source-free remote field.
The auxiliary scalar-axis derivative is identified with the
usual Fréchet direction on smooth functions. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_actual_scalar_axis_reads_same_fderiv (u:SpaceModel→ℝ) (x:SpaceModel) (i:Ix3)
    (D:DifferentiableAt ℝ u x) :
    normActualScalarAxisDir i u x=graphDir (endUnitAxis i) u x := by
  have Z : HasDerivAt (fun t:ℝ=>x+t • endUnitAxis i) (endUnitAxis i) 0 :=
    by simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (endUnitAxis i)).const_add x)
  have U : HasFDerivAt u (fderiv ℝ u x) (x+(0:ℝ) • endUnitAxis i) := by
    simpa only [zero_smul,add_zero] using D.hasFDerivAt
  have C := U.comp_hasDerivAt (0:ℝ) Z
  exact C.deriv

theorem norm_actual_scalar_axis_derivative_congr_on_ball (u v:SpaceModel→ℝ)
    (x:SpaceModel) (i:Ix3) (E:u=ᶠ[𝓝 x] v) :
    normActualScalarAxisDir i u x=normActualScalarAxisDir i v x := by
  let l := fun t:ℝ=>x+t • endUnitAxis i
  have L : Tendsto l (𝓝 0) (𝓝 x) := by
    have C : Continuous l := by unfold l;fun_prop
    have T : ContinuousAt l (0:ℝ) := C.continuousAt
    simpa only [l,zero_smul,add_zero] using T.tendsto
  exact (E.comp_tendsto L).deriv_eq

theorem norm_actual_scalar_axis_compact_anchored_Newton_solves
    (f:SpaceModel→ℝ) (S:HasCompactSupport f) (F:ContDiff ℝ ∞ f) (x:SpaceModel) :
    (∑ i:Ix3,normActualScalarAxisDir i
      (normActualScalarAxisDir i (normActualHarmonicAnchoredNewton f)) x)=f x := by
  have V : normActualHarmonicAnchoredNewton f=
      fun z=>graphNewtonConvolution f z-graphNewtonConvolution f 0 :=
    funext (norm_actual_harmonic_anchored_compact_eq f F.continuous S)
  have G : ContDiff ℝ ∞ (normActualHarmonicAnchoredNewton f) := by
    rw [V]
    exact (actualNewton_convolution_smooth f S F).sub contDiff_const
  have h (i:Ix3) : normActualScalarAxisDir i (normActualHarmonicAnchoredNewton f)=
      graphDir (endUnitAxis i) (normActualHarmonicAnchoredNewton f) :=
    funext (fun z=>norm_actual_scalar_axis_reads_same_fderiv _ z i (G.differentiable (by simp) z))
  have s (i:Ix3) : DifferentiableAt ℝ
      (graphDir (endUnitAxis i) (normActualHarmonicAnchoredNewton f)) x :=
    ((G.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) x
  simp_rw [h]
  rw [show (∑ i:Ix3,normActualScalarAxisDir i
      (graphDir (endUnitAxis i) (normActualHarmonicAnchoredNewton f)) x)=
      graphNewtonScalarLaplace (normActualHarmonicAnchoredNewton f) x from
    Finset.sum_congr rfl (fun i _=>norm_actual_scalar_axis_reads_same_fderiv _ x i (s i))]
  exact norm_actual_harmonic_anchored_compact_solves f F S x

theorem norm_actual_anchored_same_exact_axis_Laplace_on_cut_ball
    (f χ:SpaceModel→ℝ) (x:SpaceModel) (R δ C:ℝ)
    (R0:0<R) (X:‖x‖<R/4) (δ0:0<δ) (δ1:δ<1) (C0:0≤C)
    (F:Measurable f) (H:∀ y,y≠0→|f y|≤C*‖y‖^(-1-δ))
    (Chi:Measurable χ) (χp:∀ y,‖y‖≤R→χ y=1)
    (χ0:∀ y,0≤χ y) (χ1:∀ y,χ y≤1)
    (S:HasCompactSupport (fun y=>χ y*f y)) (P:ContDiff ℝ ∞ (fun y=>χ y*f y)) :
    (∑ i:Ix3,normActualScalarAxisDir i
      (normActualScalarAxisDir i (normActualHarmonicAnchoredNewton f)) x)=f x := by
  let U := fun y=>χ y*f y
  let W := fun y=>(1-χ y)*f y
  let K := normActualHarmonicAnchoredNewton U
  let D := normActualHarmonicAnchoredDistant R W
  let A := normActualHarmonicAnchoredNewton f
  have WM : Measurable W := (measurable_const.sub Chi).mul F
  have WH (y:SpaceModel) (Y:R<‖y‖) : |W y|≤C*‖y‖^(-1-δ) := by
    have N := R0.trans Y
    have T : |1-χ y|≤1 := by rw [abs_of_nonneg (sub_nonneg.mpr (χ1 y))];linarith only [χ0 y]
    rw [show W y=(1-χ y)*f y from rfl,abs_mul]
    exact (mul_le_mul T (H y (norm_pos_iff.mp N)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have WD : normActualHarmonicAnchoredNewton W=D := by
    funext z
    unfold normActualHarmonicAnchoredNewton D normActualHarmonicAnchoredDistant
    congr 1
    funext y
    by_cases Y:R<‖y‖
    · rw [indicator_of_mem (show y∈{y:SpaceModel|R<‖y‖} from Y)]
    · rw [indicator_of_notMem (show y∉{y:SpaceModel|R<‖y‖} from Y)]
      simp [W,χp y (le_of_not_gt Y)]
  have loc (p:SpaceModel) (hp:‖p‖<R/4) : A p=K p+D p := by
    have L := (norm_actual_harmonic_anchored_local_decomposition f χ p R δ C R0
      (by linarith only [hp,R0]) δ0 δ1 C0 F H Chi χp χ0 χ1 P.continuous S).1
    unfold A K
    rw [norm_actual_harmonic_anchored_compact_eq U P.continuous S,←WD]
    exact L
  have G : ContDiff ℝ ∞ K := by
    rw [show K=(fun z=>graphNewtonConvolution U z-graphNewtonConvolution U 0) from
      funext (norm_actual_harmonic_anchored_compact_eq U P.continuous S)]
    exact (actualNewton_convolution_smooth U S P).sub contDiff_const
  have E (i:Ix3) (p:SpaceModel) (hp:‖p‖<R/4) :
      normActualScalarAxisDir i A p=normActualScalarAxisDir i K p+normActualScalarAxisDir i D p := by
    have nbh : A=ᶠ[𝓝 p] (fun z=>K z+D z) :=
      Filter.Eventually.mono ((isOpen_lt continuous_norm continuous_const).mem_nhds hp) loc
    rw [norm_actual_scalar_axis_derivative_congr_on_ball A _ p i nbh]
    let l := fun t:ℝ=>p+t • endUnitAxis i
    have ld : HasDerivAt l (endUnitAxis i) 0 :=
      by simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (endUnitAxis i)).const_add p)
    have Q : HasFDerivAt K (fderiv ℝ K p) (l 0) := by
      simpa only [l,zero_smul,add_zero] using (G.differentiable (by simp) p).hasFDerivAt
    have Kd := Q.comp_hasDerivAt (0:ℝ) ld
    have Dd := norm_actual_harmonic_far_integral_first_axis_derivative W p i R δ C R0 hp.le δ0 C0 WM WH
    exact (Kd.add Dd).deriv.trans (congrArg₂ (·+·) Kd.deriv.symm Dd.deriv.symm)
  have M (i:Ix3) : normActualScalarAxisDir i (normActualScalarAxisDir i A) x=
      normActualScalarAxisDir i (normActualScalarAxisDir i K) x+
      normActualScalarAxisDir i (normActualScalarAxisDir i D) x := by
    have ef : normActualScalarAxisDir i A=ᶠ[𝓝 x]
        (fun z=>normActualScalarAxisDir i K z+normActualScalarAxisDir i D z) :=
      Filter.Eventually.mono ((isOpen_lt continuous_norm continuous_const).mem_nhds X) (E i)
    rw [norm_actual_scalar_axis_derivative_congr_on_ball _ _ x i ef]
    let l := fun t:ℝ=>x+t • endUnitAxis i
    have ld : HasDerivAt l (endUnitAxis i) 0 :=
      by simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (endUnitAxis i)).const_add x)
    have hh : normActualScalarAxisDir i K=graphDir (endUnitAxis i) K :=
      funext (fun z=>norm_actual_scalar_axis_reads_same_fderiv _ z i (G.differentiable (by simp) z))
    simp_rw [hh]
    have J : DifferentiableAt ℝ (graphDir (endUnitAxis i) K) x :=
      ((G.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) x
    have Q : HasFDerivAt (graphDir (endUnitAxis i) K) (fderiv ℝ (graphDir (endUnitAxis i) K) x) (l 0) := by
      simpa only [l,zero_smul,add_zero] using J.hasFDerivAt
    have Kd := Q.comp_hasDerivAt (0:ℝ) ld
    have De : (fun t=>normActualScalarAxisDir i D (l t))=ᶠ[𝓝 0]
        (fun t=>∫ y,({z:SpaceModel|R<‖z‖}:Set SpaceModel).indicator
          (fun z=>graphNewtonGradient (l t-z) i*W z) y) := by
      let T : Set ℝ := {t|‖l t‖<R/4}
      have Tl : IsOpen T := isOpen_lt (continuous_norm.comp (by unfold l;fun_prop)) continuous_const
      have x0 : (0:ℝ)∈T := by simpa [T,l] using X
      exact Filter.Eventually.mono (Tl.mem_nhds x0) fun t ht=>
        (norm_actual_harmonic_far_integral_first_axis_derivative W (l t) i R δ C R0
          (le_of_lt ht) δ0 C0 WM WH).deriv
    have Dd := (norm_actual_harmonic_far_integral_second_axis_derivative W x i i R δ C R0
      X.le δ0 C0 WM WH).congr_of_eventuallyEq De
    exact (Kd.add Dd).deriv.trans (congrArg₂ (·+·) Kd.deriv.symm Dd.deriv.symm)
  calc
    _=(∑ i:Ix3,(normActualScalarAxisDir i (normActualScalarAxisDir i K) x+
      normActualScalarAxisDir i (normActualScalarAxisDir i D) x)) :=
      Finset.sum_congr rfl (fun i _=>M i)
    _=U x+0 := by
      rw [Finset.sum_add_distrib]
      exact congrArg₂ (·+·) (norm_actual_scalar_axis_compact_anchored_Newton_solves U S P x)
        (norm_actual_harmonic_far_laplacian_zero W x R δ C R0 X δ0 C0 WM WH)
    _=f x := by simp [U,χp x (by linarith only [X,R0])]

end
end EMClassification
#print axioms EMClassification.norm_actual_scalar_axis_reads_same_fderiv
#print axioms EMClassification.norm_actual_scalar_axis_compact_anchored_Newton_solves
#print axioms EMClassification.norm_actual_anchored_same_exact_axis_Laplace_on_cut_ball
