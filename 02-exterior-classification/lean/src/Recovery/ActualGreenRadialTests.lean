import integration_tod3.RecoveryActualGreenWeakCurrent
import TOD4_SCHAUDER_NEWTON_ACTUAL_HESSIAN_R5
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A physical radial cutoff produces the literal spherical
normal-current test in the same Euclidean measure. Centering is a
Haar translation and the radial Jacobian is r², with no extra
coefficient or change of fields. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory Metric Function Tod4 SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def actualMPDistanceCutoff (a : SpaceModel) (k : ℝ→ℝ) (x : SpaceModel) : ℝ :=
  k ‖x-a‖

def actualMPCurrentTest (J : Ix3→SpaceModel→ℝ) (χ : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  ∑ i : Ix3,normCutSpatialPartial χ x i*J i x

def actualMPNormalSphereRead (J : Ix3→SpaceModel→ℝ) (a : SpaceModel) (r : ℝ)
    (ang : GraphUnitSphere) : ℝ :=
  r^2*(∑ i : Ix3,J i (actualMPGreenSpherePoint a r ang)*ang.val i)

theorem actual_MP_distance_cutoff_derivative_slot
    (a x : SpaceModel) (k : ℝ→ℝ) (hx : x≠a)
    (kd : DifferentiableAt ℝ k ‖x-a‖) (i : Ix3) :
    normCutSpatialPartial (actualMPDistanceCutoff a k) x i =
      deriv k ‖x-a‖ * ((x-a) i/‖x-a‖) := by
  let f := fun y : SpaceModel=>y-a
  let n := fun y : SpaceModel=>‖f y‖
  let E := endUnitAxis i
  have fp : 0<‖f x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have F : HasFDerivAt f (ContinuousLinearMap.id ℝ SpaceModel) x := by
    simpa only [id_eq] using (hasFDerivAt_id (𝕜:=ℝ) x).sub_const a
  have N : DifferentiableAt ℝ n x :=
    (F.differentiableAt.norm ℝ (sub_ne_zero.mpr hx))
  have Q : DifferentiableAt ℝ graphNewtonQ (f x) := by
    unfold graphNewtonQ
    apply DifferentiableAt.fun_sum
    intro j _
    exact (PiLp.proj 2 (fun _ : Ix3=>ℝ) j).differentiableAt.pow 2
  have QD := (Q.hasFDerivAt.comp x F).fderiv
  have map : (n*n)=graphNewtonQ ∘ f := by
    funext y
    change ‖f y‖*‖f y‖=graphNewtonQ (f y)
    rw [graphNewtonQ_norm,pow_two]
  have nd := (N.hasFDerivAt.mul N.hasFDerivAt).fderiv
  rw [map,QD] at nd
  have g := congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L E) nd
  change (fderiv ℝ graphNewtonQ (f x)) E =
    (n x • fderiv ℝ n x+n x • fderiv ℝ n x) E at g
  have ax : (∑ j : Ix3,f x j*E j)=f x i := by
    have e (j : Ix3) : E j=(if i=j then (1:ℝ) else 0) := rfl
    simp [e,mul_ite]
  simp only [actualGraphNewtonQ_first,ax,add_apply,smul_apply,smul_eq_mul] at g
  have ne : (fderiv ℝ n x) E=f x i/n x := by
    apply (eq_div_iff fp.ne').mpr
    linarith only [g]
  have DD := (kd.hasDerivAt.comp_hasFDerivAt x N.hasFDerivAt).fderiv
  change fderiv ℝ (actualMPDistanceCutoff a k) x=_ at DD
  unfold normCutSpatialPartial
  rw [DD]
  simp only [smul_apply,smul_eq_mul]
  exact congrArg (fun u : ℝ=>deriv k ‖x-a‖*u) ne

theorem actual_MP_centered_Haar_polar
    (F : SpaceModel→ℝ) (I : Integrable F volume) (a : SpaceModel) :
    (∫ y,F y)=∫ ang : GraphUnitSphere,
      (∫ r in Ioi (0:ℝ),r^2*F (actualMPGreenSpherePoint a r ang))
        ∂(volume : Measure SpaceModel).toSphere := by
  let T : SpaceModel→ℝ := fun y=>F (y+a)
  let g := fun y : SpaceModel=>y+a
  have P := measurePreserving_add_right (volume : Measure SpaceModel) a
  have et : Isometry g := by
    intro x y
    change edist (x+a) (y+a)=edist x y
    rw [edist_dist,edist_dist,dist_eq_norm,dist_eq_norm,add_sub_add_right_eq_sub]
  have TI : Integrable T volume := (P.integrable_comp_emb et.isClosedEmbedding.measurableEmbedding).mpr I
  calc
    _=(∫ x,T x) := (integral_add_right_eq_self (μ:=volume) F a).symm
    _=_ := by
      rw [actualGraphPolar_integral_three _ TI]
      apply integral_congr_ae
      exact Eventually.of_forall (fun ang=>setIntegral_congr_fun measurableSet_Ioi
        (fun r _=>by unfold T actualMPGreenSpherePoint; rw [add_comm a]))

theorem actual_MP_polar_radial_flux_test
    (J : Ix3→SpaceModel→ℝ) (a : SpaceModel) (k : ℝ→ℝ)
    (kd : ∀ r>0,DifferentiableAt ℝ k r)
    (I : Integrable (actualMPCurrentTest J (actualMPDistanceCutoff a k)) volume) :
    (∫ y,actualMPCurrentTest J (actualMPDistanceCutoff a k) y)=
      ∫ ang : GraphUnitSphere,(∫ r in Ioi (0:ℝ),deriv k r*actualMPNormalSphereRead J a r ang)
        ∂(volume : Measure SpaceModel).toSphere := by
  rw [actual_MP_centered_Haar_polar _ I a]
  apply integral_congr_ae
  refine Eventually.of_forall (fun ang=>setIntegral_congr_fun measurableSet_Ioi (fun r hr=>?_))
  let y := actualMPGreenSpherePoint a r ang
  have rp : 0<r := hr
  have d : ‖y-a‖=r := by rw [←dist_eq_norm,actual_MP_sphere_ray_dist,abs_of_pos rp]
  have ya : y≠a := by
    intro eq
    rw [eq,sub_self,norm_zero] at d
    exact rp.ne' d.symm
  have yv : y-a=r • ang.val := add_sub_cancel_left _ _
  have dh (i : Ix3) :
      normCutSpatialPartial (actualMPDistanceCutoff a k) y i=deriv k r*ang.val i := by
    have K : DifferentiableAt ℝ k ‖y-a‖ := d.symm ▸ kd r rp
    rw [actual_MP_distance_cutoff_derivative_slot a y k ya K i,d,yv]
    change deriv k r*((r*ang.val i)/r)=deriv k r*ang.val i
    field_simp [rp.ne']
  have E : actualMPCurrentTest J (actualMPDistanceCutoff a k) y=
      deriv k r*(∑ i : Ix3,J i y*ang.val i) := by
    unfold actualMPCurrentTest
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [dh]
    ring
  change r^2*actualMPCurrentTest J (actualMPDistanceCutoff a k) y=_
  rw [E]
  unfold actualMPNormalSphereRead
  ring

#print axioms actual_MP_distance_cutoff_derivative_slot
#print axioms actual_MP_centered_Haar_polar
#print axioms actual_MP_polar_radial_flux_test
end
end EMClassification.Tod3.Recovery
