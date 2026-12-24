import TOD2_REALIZATION_KN_ACTUAL_NATIVE_ORIENTED_Q_SPHERE_R4
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Each genuine nonpolar unit vector is met by the same oriented
q-parameterization, with a strictly positive local radius and no
remaining sphere-chart coverage hypothesis. -/
namespace EMClassification.KNConverse
open Set Function
noncomputable section
set_option autoImplicit false

theorem kn_actual_positive_latitude_has_southward_coordinate_and_true_polar_read
    (q φ dq dφ:ℝ) (Q:q∈Ioo (-1:ℝ) 1) :
    let θ:=Real.arccos (-q)
    Real.cos θ= -q∧Real.sin θ=knActualPositiveLatRadius q∧
      knActualPositiveLatSphere q φ=originalSpherePoint θ φ∧
      knActualPositiveLatVelocity q φ dq dφ=
        originalSphereVelocity θ φ (dq/knActualPositiveLatRadius q) dφ := by
  intro θ
  have qn : (-1:ℝ)≤-q:=by linarith only [Q.2]
  have qp : -q≤1:=by linarith only [Q.1]
  have c : Real.cos θ= -q:=Real.cos_arccos qn qp
  have s : Real.sin θ=knActualPositiveLatRadius q := by
    unfold θ knActualPositiveLatRadius
    rw [Real.sin_arccos,neg_sq]
  have p:knActualPositiveLatRadius q≠0:=(kn_original_positive_latitude_radius_and_unit q φ Q).1.ne'
  refine ⟨c,s,?_,?_⟩
  · funext i
    fin_cases i <;> simp [knActualPositiveLatSphere,originalSpherePoint,c,s]
  · funext i
    fin_cases i <;> simp [knActualPositiveLatVelocity,originalSphereVelocity,c,s] <;>
      field_simp [p]

theorem kn_actual_q_azimuth_native_rows_span_the_true_three_sphere_slots
    (q φ dq dφ:ℝ) (Q:q∈Ioo (-1:ℝ) 1)
    (Z:knActualPositiveLatVelocity q φ dq dφ=0) : dq=0∧dφ=0 := by
  have R:0<knActualPositiveLatRadius q:=(kn_original_positive_latitude_radius_and_unit q φ Q).1
  have n : -dq=0 := congrFun Z 2
  have D : dq=0 := by linarith only [n]
  have e0 :=congrFun Z 0
  have e1 :=congrFun Z 1
  change (-q/knActualPositiveLatRadius q)*Real.cos φ*dq-knActualPositiveLatRadius q*Real.sin φ*dφ=0 at e0
  change (-q/knActualPositiveLatRadius q)*Real.sin φ*dq+knActualPositiveLatRadius q*Real.cos φ*dφ=0 at e1
  rw [D,mul_zero] at e0 e1
  have H : knActualPositiveLatRadius q*dφ=0 := by
    linear_combination -Real.sin φ*e0+Real.cos φ*e1-
      knActualPositiveLatRadius q*dφ*(Real.sin_sq_add_cos_sq φ)
  exact ⟨D,(mul_eq_zero.mp H).resolve_left R.ne'⟩

theorem kn_actual_native_oriented_latitude_map_covers_every_nonpole
    (n:KNUnitDirection) (P:|n.val 2|<1) :
    ∃ q φ:ℝ,q∈Ioo (-1:ℝ) 1∧q= -n.val 2∧knActualPositiveLatSphere q φ=n.val := by
  let q := -n.val 2
  have Q:q∈Ioo (-1:ℝ) 1 := by
    obtain ⟨L,U⟩:=abs_lt.mp P
    exact ⟨by linarith only [L,U,show q= -n.val 2 from rfl],
      by linarith only [L,U,show q= -n.val 2 from rfl]⟩
  let r:=knActualPositiveLatRadius q
  have ⟨r0,r2,_⟩:=kn_original_positive_latitude_radius_and_unit q 0 Q
  change 0<r at r0
  change r^2=1-q^2 at r2
  have N : n.val 0^2+n.val 1^2+n.val 2^2=1 := by
    simpa only [spatialDot,Fin.sum_univ_three,←pow_two] using n.property
  let x:=n.val 0/r
  let y:=n.val 1/r
  have XY:x^2+y^2=1 := by
    unfold x y
    field_simp [r0.ne']
    dsimp only [q] at r2
    nlinarith only [N,r2]
  have bx:x∈Icc (-1:ℝ) 1 := by
    constructor <;> nlinarith only [XY,sq_nonneg y,sq_nonneg (x-1),sq_nonneg (x+1)]
  let τ:=Real.arccos x
  have C:Real.cos τ=x:=Real.cos_arccos bx.1 bx.2
  have S:Real.sin τ=|y| := by
    unfold τ
    rw [Real.sin_arccos,show 1-x^2=y^2 by linarith only [XY],Real.sqrt_sq_eq_abs]
  let φ:=if 0≤y then τ else -τ
  have c : Real.cos φ=x := by
    by_cases h:0≤y <;> simp [φ,h,C]
  have s : Real.sin φ=y := by
    by_cases h:0≤y
    · simp [φ,h,S,abs_of_nonneg h]
    · simp [φ,h,S,abs_of_neg (lt_of_not_ge h)]
  refine ⟨q,φ,Q,rfl,?_⟩
  funext i
  fin_cases i
  · change r*Real.cos φ=n.val 0
    rw [c]
    unfold x
    field_simp [r0.ne']
  · change r*Real.sin φ=n.val 1
    rw [s]
    unfold y
    field_simp [r0.ne']
  · simp [knActualPositiveLatSphere,q]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_positive_latitude_has_southward_coordinate_and_true_polar_read
#print axioms EMClassification.KNConverse.kn_actual_q_azimuth_native_rows_span_the_true_three_sphere_slots
#print axioms EMClassification.KNConverse.kn_actual_native_oriented_latitude_map_covers_every_nonpole
