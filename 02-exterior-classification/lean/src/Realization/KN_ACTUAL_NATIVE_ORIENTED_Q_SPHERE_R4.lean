import TOD2_REALIZATION_KN_ACTUAL_FULL_NATIVE_OBSERVATIONS_SMOOTH_R6
import TOD2_REALIZATION_KN_ACTUAL_SPHERE_AXIS_FORM_R3

/-! Genuine off-axis coordinates of the published whole sphere.
The sign q=−cosθ is fixed by the original oriented q cylinder;
actual first derivatives are computed without silently choosing θ. -/
namespace EMClassification.KNConverse
open Set Function Filter
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

def knActualPositiveLatRadius (q:ℝ) : ℝ := Real.sqrt (1-q^2)

def knActualPositiveLatSphere (q φ:ℝ) : Fin 3→ℝ :=
  ![knActualPositiveLatRadius q*Real.cos φ,knActualPositiveLatRadius q*Real.sin φ,-q]

def knActualPositiveLatVelocity (q φ dq dφ:ℝ) : Fin 3→ℝ :=
  ![(-q/knActualPositiveLatRadius q)*Real.cos φ*dq-knActualPositiveLatRadius q*Real.sin φ*dφ,
    (-q/knActualPositiveLatRadius q)*Real.sin φ*dq+knActualPositiveLatRadius q*Real.cos φ*dφ,-dq]

theorem kn_original_positive_latitude_radius_and_unit (q φ:ℝ) (Q:q∈Ioo (-1:ℝ) 1) :
    0<knActualPositiveLatRadius q∧
    (knActualPositiveLatRadius q)^2=1-q^2∧
    spatialDot (knActualPositiveLatSphere q φ) (knActualPositiveLatSphere q φ)=1 := by
  have D : 0<1-q^2 := by
    have H:=mul_pos (sub_pos.mpr Q.2) (by linarith only [Q.1] : 0<1+q)
    nlinarith only [H]
  have S : (knActualPositiveLatRadius q)^2=1-q^2 := Real.sq_sqrt D.le
  refine ⟨Real.sqrt_pos.2 D,S,?_⟩
  unfold spatialDot
  rw [Fin.sum_univ_three]
  change (knActualPositiveLatRadius q*Real.cos φ)*(knActualPositiveLatRadius q*Real.cos φ)+
    (knActualPositiveLatRadius q*Real.sin φ)*(knActualPositiveLatRadius q*Real.sin φ)+(-q)*(-q)=1
  simp only [←pow_two]
  have T:=Real.sin_sq_add_cos_sq φ
  linear_combination (knActualPositiveLatRadius q)^2*T+S

theorem kn_actual_positive_latitude_slots_have_true_first_derivatives
    (q φ dq dφ:ℝ) (Q:q∈Ioo (-1:ℝ) 1) (i:Fin 3) :
    HasDerivAt (fun t:ℝ=>knActualPositiveLatSphere (q+t*dq) (φ+t*dφ) i)
      (knActualPositiveLatVelocity q φ dq dφ i) 0 := by
  have ⟨r0,S,_⟩:=kn_original_positive_latitude_radius_and_unit q φ Q
  have d0 : 0<1-q^2 := S ▸ sq_pos_of_pos r0
  have l (a b:ℝ) : HasDerivAt (fun t:ℝ=>a+t*b) b 0 := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const b).const_add a
  have l0 (a b:ℝ) : a+0*b=a := by simp
  have D := ((l q dq).pow 2).const_sub 1
  have h : HasDerivAt Real.sqrt (1/(2*knActualPositiveLatRadius q)) (1-(q+0*dq)^2) := by
    rw [l0]
    exact Real.hasDerivAt_sqrt d0.ne'
  have R := h.comp 0 D
  have R' : HasDerivAt (fun t:ℝ=>knActualPositiveLatRadius (q+t*dq))
      ((-q/knActualPositiveLatRadius q)*dq) 0 := by
    apply R.congr_deriv
    simp only [l0, Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one]
    field_simp [r0.ne']
  have SD : HasDerivAt (fun t:ℝ=>Real.sin (φ+t*dφ)) (Real.cos φ*dφ) 0 := by
    have H : HasDerivAt Real.sin (Real.cos φ) (φ+0*dφ) := (l0 φ dφ).symm ▸ Real.hasDerivAt_sin φ
    exact H.comp 0 (l φ dφ)
  have CD : HasDerivAt (fun t:ℝ=>Real.cos (φ+t*dφ)) (-Real.sin φ*dφ) 0 := by
    have H : HasDerivAt Real.cos (-Real.sin φ) (φ+0*dφ) := (l0 φ dφ).symm ▸ Real.hasDerivAt_cos φ
    exact H.comp 0 (l φ dφ)
  fin_cases i
  · apply (R'.mul CD).congr_deriv
    simp [knActualPositiveLatVelocity]
    ring
  · apply (R'.mul SD).congr_deriv
    simp [knActualPositiveLatVelocity]
    ring
  · exact (l q dq).neg

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_original_positive_latitude_radius_and_unit
#print axioms EMClassification.KNConverse.kn_actual_positive_latitude_slots_have_true_first_derivatives
