import TOD2_NORM_HARMONIC_ACTUAL_RECEIVING_TAIL_HAS_AXIS_DERIVATIVES
import TOD2_NORM_HARMONIC_ACTUAL_NO_RECENTER_SPLIT_R2
import TOD2_NORM_HARMONIC_ACTUAL_ANCHORED_LOCAL_RIGHT_INVERSE_R7

/-! The true Hessian of one anchored Newton correction is the
sum of its genuine compact-core Hessian and the same distant
kernel derivative; the compact datum need only produce a C² potential. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem norm_actual_has_axis_derivative_of_frechet
    (u:SpaceModel→ℝ) (q:SpaceModel) (i:Ix3) (P:DifferentiableAt ℝ u q) :
    HasDerivAt (fun t:ℝ=>u (q+t • endUnitAxis i)) (graphDir (endUnitAxis i) u q) 0 := by
  have L : HasDerivAt (fun t:ℝ=>q+t • endUnitAxis i) (endUnitAxis i) 0 :=
    by simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (endUnitAxis i)).const_add q)
  have V : HasFDerivAt u (fderiv ℝ u q) (q+(0:ℝ) • endUnitAxis i) := by
    simpa only [zero_smul,add_zero] using P.hasFDerivAt
  exact V.comp_hasDerivAt (0:ℝ) L

set_option maxHeartbeats 750000 in
theorem norm_actual_harmonic_receiving_true_axis_hessian_split
    (f χ:SpaceModel→ℝ) (x:SpaceModel) (R δ A:ℝ) (R0:0<R)
    (δ0:0<δ) (δ1:δ<1) (A0:0≤A)
    (F:Measurable f) (W:∀y,|f y|≤A*normHarmonicRadius y^(-(1+δ)))
    (M:Measurable χ) (χ0:∀y,0≤χ y) (χ1:∀y,χ y≤1)
    (P:∀y,‖y‖≤R→χ (x+y)=1)
    (C:Continuous (fun y=>χ y*f y)) (S:HasCompactSupport (fun y=>χ y*f y))
    (N:ContDiff ℝ 2 (graphNewtonConvolution (fun y=>χ y*f y))) :
    let u := fun y=>χ y*f y
    let w := fun y=>(1-χ y)*f y
    let K := normActualHarmonicAnchoredNewton f
    let L : Set SpaceModel := {y|R<‖y‖}
    ∀ z:SpaceModel,‖z‖<R/4→∀i j:Ix3,
      HasDerivAt (fun t:ℝ=>K ((x+z)+t • endUnitAxis i))
        (graphDir (endUnitAxis i) (graphNewtonConvolution u) (x+z)+
          ∫ y,L.indicator (fun p=>graphNewtonGradient (z-p) i*w (x+p)) y) 0 ∧
      HasDerivAt (fun t:ℝ=>normActualScalarAxisDir i K ((x+z)+t • endUnitAxis j))
        (graphDir (endUnitAxis j) (graphDir (endUnitAxis i) (graphNewtonConvolution u)) (x+z)+
          ∫ y,L.indicator (fun p=>graphNewtonHessian (z-p) i j*w (x+p)) y) 0 := by
  let u := fun y=>χ y*f y
  let w := fun y=>(1-χ y)*f y
  let K := normActualHarmonicAnchoredNewton f
  let D := normActualHarmonicAnchoredNewton w
  let V := graphNewtonConvolution u
  let L : Set SpaceModel := {y|R<‖y‖}
  have Wm : Measurable w := (measurable_const.sub M).mul F
  have Z0 (y:SpaceModel) (Y:‖y‖≤R) : w (x+y)=0 := by
    simp only [w,P y Y,sub_self,zero_mul]
  have H := norm_actual_harmonic_anchored_split_any_receiving_cutoff f χ δ A δ0 δ1 A0 F W M χ0 χ1
  have E (q:SpaceModel) : K q=(V q-V 0)+D q := by
    have e := congr_fun H.2.2 q
    exact e.trans (congrArg (fun a=>a+D q) (norm_actual_harmonic_anchored_compact_eq u C S q))
  have T (z:SpaceModel) (hz:‖z‖<R/4) (i j:Ix3) :=
    norm_actual_Harmonic_receiving_tail_has_axis_derivatives w x z R δ A R0 δ0 δ1 A0
      hz Wm H.2.1 Z0 i j
  have N' : ContDiff ℝ 2 V := N
  have Vd (q:SpaceModel) : DifferentiableAt ℝ V q := N'.differentiable (by norm_num) q
  have Vdd (i:Ix3) (q:SpaceModel) : DifferentiableAt ℝ (graphDir (endUnitAxis i) V) q :=
    ((N'.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero q
  have A1 (z:SpaceModel) (hz:‖z‖<R/4) (i:Ix3) :
      HasDerivAt (fun t:ℝ=>K ((x+z)+t • endUnitAxis i))
        (graphDir (endUnitAxis i) V (x+z)+
          ∫ y,L.indicator (fun p=>graphNewtonGradient (z-p) i*w (x+p)) y) 0 := by
    have Hq := ((norm_actual_has_axis_derivative_of_frechet V (x+z) i (Vd (x+z))).sub_const
      (V 0)).add (T z hz i i).1
    exact Hq.congr_of_eventuallyEq (Eventually.of_forall fun t=>E ((x+z)+t • endUnitAxis i))
  change ∀ z:SpaceModel,‖z‖<R/4→∀i j:Ix3,_
  intro z hz i j
  refine ⟨A1 z hz i,?_⟩
  let tSet : Set ℝ := {t|‖z+t • endUnitAxis j‖<R/4}
  have tO : IsOpen tSet := isOpen_lt (continuous_norm.comp (by fun_prop)) continuous_const
  have t0 : (0:ℝ)∈tSet := by simpa only [tSet,mem_ofPred_eq,zero_smul,add_zero] using hz
  have Hq := (norm_actual_has_axis_derivative_of_frechet _ (x+z) j (Vdd i (x+z))).add (T z hz i j).2
  apply Hq.congr_of_eventuallyEq
  filter_upwards [tO.mem_nhds t0] with t ht
  let p := z+t • endUnitAxis j
  have Ht : ‖p‖<R/4 := ht
  have Pp : (x+z)+t • endUnitAxis j=x+p := add_assoc _ _ _
  change normActualScalarAxisDir i K ((x+z)+t • endUnitAxis j)=
    graphDir (endUnitAxis i) V ((x+z)+t • endUnitAxis j)+
      normActualScalarAxisDir i D ((x+z)+t • endUnitAxis j)
  rw [Pp]
  exact (A1 p Ht i).deriv.trans (congrArg (graphDir (endUnitAxis i) V (x+p)+·)
    ((T p Ht i i).1.deriv).symm)

end
end EMClassification
#print axioms EMClassification.norm_actual_has_axis_derivative_of_frechet
#print axioms EMClassification.norm_actual_harmonic_receiving_true_axis_hessian_split
