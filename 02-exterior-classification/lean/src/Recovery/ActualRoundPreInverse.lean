import integration_tod3.RecoveryActualRoundAngularChart
import integration_tod3.PhysicalKNInverse

/-! The actual round product geometry before the stationary
inverse. The genuine angular derivative columns produce the
shift form and the cylindrical metric; the original lapse
potential fixes both the real inverse scale and the same
linear rank-one inverse, including the zero-spin parameter. -/
namespace EMClassification.Tod3.Recovery
open PairedGeometry Inverse
open scoped BigOperators
noncomputable section

def actualRoundCylAngularVelocity (a θ φ : ℝ) (v : V4) : V3 :=
  v 2 • actualRoundAngularTheta θ φ+(v 3-a*v 0) • actualRoundAngularPhi θ φ

theorem actual_round_angular_velocity_pair
    (a θ φ : ℝ) (v w : V4) :
    dot3 (actualRoundCylAngularVelocity a θ φ v) (actualRoundCylAngularVelocity a θ φ w) =
      v 2*w 2+(Real.sin θ)^2*(v 3-a*v 0)*(w 3-a*w 0) := by
  let u := actualRoundAngularTheta θ φ
  let t := actualRoundAngularPhi θ φ
  obtain ⟨_,hu,ht,ort,_,_⟩ := actual_round_angular_metric_all_slots θ φ
  have ort' : dot3 t u=0 := by
    have e : dot3 t u=dot3 u t := by unfold dot3; ring
    exact e.trans ort
  change dot3 (v 2 • u+(v 3-a*v 0) • t) (w 2 • u+(w 3-a*w 0) • t)=_
  have id : dot3 (v 2 • u+(v 3-a*v 0) • t) (w 2 • u+(w 3-a*w 0) • t)=
      v 2*w 2*sq3 u+(v 3-a*v 0)*(w 3-a*w 0)*sq3 t+
      v 2*(w 3-a*w 0)*dot3 u t+(v 3-a*v 0)*w 2*dot3 t u := by
    simp only [sq3,dot3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [id,hu,ht,ort,ort']
  ring

theorem actual_round_transformed_metric_reads_cylinder
    (N a θ φ : ℝ) (g₀ : V4→V4→ℝ)
    (read : ∀ v w,g₀ v w= -N^2*v 0*w 0+(v 1/N)*(w 1/N)+
      dot3 (actualRoundCylAngularVelocity a θ φ v) (actualRoundCylAngularVelocity a θ φ w)) :
    ∀ v w,g₀ v w=cylinderMetric (N^2) a (Real.sin θ) v w := by
  intro v w
  rw [read,actual_round_angular_velocity_pair]
  unfold cylinderMetric
  rw [div_mul_div_comm,←pow_two]
  ring

theorem actual_round_shift_one_reads_rank_inverse
    (r a θ φ : ℝ) (W : V4→ₗ[ℝ]ℝ)
    (read : ∀ v,W v=v 0-Dscale r a (Real.cos θ)*
      (v 0+dot3 ((-a) • actualRoundAngularPhi θ φ)
        (v 2 • actualRoundAngularTheta θ φ+v 3 • actualRoundAngularPhi θ φ))) :
    W=fiberW r a (Real.cos θ) (Real.sin θ) := by
  apply LinearMap.ext
  intro v
  obtain ⟨_,_,hp,ort,_,_⟩ := actual_round_angular_metric_all_slots θ φ
  let u := actualRoundAngularTheta θ φ
  let t := actualRoundAngularPhi θ φ
  have ort' : dot3 t u=0 := by
    have e : dot3 t u=dot3 u t := by unfold dot3; ring
    exact e.trans ort
  have E : dot3 ((-a) • t) (v 2 • u+v 3 • t)=
      (-a)*v 2*dot3 t u+(-a)*v 3*sq3 t := by
    simp only [dot3,sq3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [read,E,ort',hp]
  unfold fiberW
  simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  ring

theorem actual_round_potential_inverse_scale
    (r a c : ℝ) (r0 : 0<r) :
    (Dscale r a c:ℂ)=knU r a c*star (knU r a c) ∧ star (knU r a c)≠0 := by
  have n : Complex.mk r (a*c)≠0 := by
    intro e
    have H := congrArg Complex.re e
    exact r0.ne' H
  have abs : Complex.normSq (Complex.mk r (a*c))=sigmaQ r a c := by
    unfold Complex.normSq sigmaQ
    simp
    ring
  constructor
  · have e := Complex.mul_conj (knU r a c)
    change knU r a c*star (knU r a c)=(Complex.normSq (knU r a c):ℂ) at e
    rw [e,knU,Complex.normSq_inv,abs]
    norm_cast
  · exact star_ne_zero.mpr (inv_ne_zero n)

#print axioms actual_round_angular_velocity_pair
#print axioms actual_round_transformed_metric_reads_cylinder
#print axioms actual_round_shift_one_reads_rank_inverse
#print axioms actual_round_potential_inverse_scale
end
end EMClassification.Tod3.Recovery
