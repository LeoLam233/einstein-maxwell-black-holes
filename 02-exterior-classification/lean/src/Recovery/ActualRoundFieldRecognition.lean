import integration_tod3.RecoveryActualRoundWrittenEval
import TOD4_HORIZONTAL_ACTUAL_RANK_VECTORS_R2

/-! C30R L5385–5415, original tensor recognition. The angular kinetic
read, the original auxiliary primitive, and the two real transformed
Maxwell fields attach to a *single* actual registered rotation. The
electromagnetic phase and Hodge slot are derived on that same rotation,
so they are not separately assumed model data. -/
namespace EMClassification.Tod3.Recovery
open StationaryTransform StationaryRicci Tod4 KNConverse
open EMClassification.StationaryRotation
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

abbrev vector4 := Inverse.V4

def actualRoundWrittenPrimitive (w : vector4) : vector4 →ₗ[ℝ] ℝ :=
  ∑ i, w i • LinearMap.proj i

theorem actual_round_written_primitive_eval (w v : vector4) :
    actualRoundWrittenPrimitive w v=∑ i,w i*v i := by
  simp [actualRoundWrittenPrimitive,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem actual_round_matrix_inverse_vector (T w v : vector4) :
    actualRankB T w *ᵥ v=v-(actualRoundWrittenPrimitive w v) • T := by
  funext j
  rw [actualRankB,Matrix.sub_mulVec,Matrix.one_mulVec,actual_round_written_primitive_eval]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,rankTerm_slot,dotProduct]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actual_round_frame_eval_real_scale (D : ℝ) (G : R4) (v q : vector4) :
    frameTwoEval (D • G) v q=D*frameTwoEval G v q := by
  simp only [frameTwoEval_read,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

set_option maxHeartbeats 1300000 in
theorem actual_round_original_ur_rank_metric_Maxwell
    (g : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→vector4) (x : SpaceTimeModel)
    (N r a θ φ β : ℝ) (np : 0<N) (rp : 0<r) (sp : 0<Real.sin θ)
    (u : U x=Inverse.knU r a (Real.cos θ))
    (hp : Φ x=(β:ℂ)*U x)
    (wRead : ∀ v,actualRoundWrittenPrimitive (w (Real.pi/2) x) v =
      v 0-Inverse.Dscale r a (Real.cos θ)*
      (v 0+PairedGeometry.dot3 ((-a) • actualRoundAngularPhi θ φ)
        (v 2 • actualRoundAngularTheta θ φ+v 3 • actualRoundAngularPhi θ φ)))
    (metricRead : ∀ v q, frameTwoEval (registeredAngleMetric g U w (Real.pi/2) x) v q =
      -N^2*v 0*q 0+(v 1/N)*(q 1/N)+
      PairedGeometry.dot3 (actualRoundCylAngularVelocity a θ φ v) (actualRoundCylAngularVelocity a θ φ q))
    (p1d : IsWrittenSelfDual (registeredAngleMetric g U w (Real.pi/2))
      (registeredAngleFirst U Φ F H w (Real.pi/2)) x)
    (p2d : IsWrittenSelfDual (registeredAngleMetric g U w (Real.pi/2))
      (registeredAngleSecond U H w (Real.pi/2)) x)
    (p1 : readRealTwo (registeredAngleFirst U Φ F H w (Real.pi/2)) x=0)
    (p2 : readRealTwo (registeredAngleSecond U H w (Real.pi/2)) x=actualKNSeedElectricTwo) :
    ∀ v q,
      frameTwoEval (g x) v q=Inverse.knMetric (N^2) r a (Real.cos θ) (Real.sin θ) v q ∧
      actualWrittenComplexEval (F x) v q=(β:ℂ)*(U x)^2*
        Inverse.knWedges r a (Real.sin θ) v q ∧
      (actualWrittenComplexEval (F x) v q).re =
        β/(Inverse.sigmaQ r a (Real.cos θ))^2*
          ((r^2-a^2*(Real.cos θ)^2)*Inverse.wedgeEval (fun z=>z 1) (Inverse.η a (Real.sin θ)) v q+
            2*a*r*Real.cos θ*Real.sin θ*Inverse.wedgeEval (fun z=>z 2) (Inverse.ξ r a) v q) := by
  let t := Real.pi/2
  let D := Inverse.Dscale r a (Real.cos θ)
  let L := Inverse.fiberW r a (Real.cos θ) (Real.sin θ)
  let T := Inverse.station
  let P := registeredAngleMetric g U w t
  let B := actualRankB stationTime (w t x)
  let A := actualRankA stationTime (w t x) (registeredAngleD U t x)
  have TT : stationTime=T := by
    funext i
    fin_cases i <;> rfl
  have LW : actualRoundWrittenPrimitive (w t x)=L :=
    actual_round_shift_one_reads_rank_inverse r a θ φ _ wRead
  obtain ⟨cD,cn⟩ := actual_round_potential_inverse_scale r a (Real.cos θ) rp
  rw [←u] at cD cn
  have U0 : U x≠0 := fun h=>cn (by simp [h])
  have dU : registeredAngleD U t x=D := by
    unfold registeredAngleD
    rw [kn_sZero_actual_angle_uses_U]
    apply Complex.ofReal_injective
    exact (Complex.mul_conj (U x)).symm.trans cD.symm
  have normW : (∑ i,stationTime i*w t x i)=1-registeredAngleD U t x := by
    rw [dU,TT,show (∑ i,T i*w t x i)=actualRoundWrittenPrimitive (w t x) T by
      rw [actual_round_written_primitive_eval]; simp only [mul_comm]]
    rw [LW]
    exact Inverse.exact_stationary_w r a (Real.cos θ) (Real.sin θ)
  have AV (z : vector4) : A*ᵥz=rankOne T L D z := by
    rw [show A=actualRankA stationTime (w t x) (registeredAngleD U t x) from rfl,
      actualHorizontalRank_mulVec,←actual_round_written_primitive_eval,LW,TT,dU]
    rfl
  have BV (z : vector4) : B*ᵥz=Inverse.invCylinder r a (Real.cos θ) (Real.sin θ) z := by
    rw [show B=actualRankB stationTime (w t x) from rfl,actual_round_matrix_inverse_vector,LW,TT]
    rfl
  have cyl : ∀ v q,frameTwoEval (P x) v q=
      Inverse.cylinderMetric (N^2) a (Real.sin θ) v q :=
    actual_round_transformed_metric_reads_cylinder N a θ φ _ metricRead
  have M : P x=actualRoundCylinderMetricMatrix (N^2) a (Real.sin θ) := by
    ext i j
    rw [←frameTwoEval_axes (P x) i j,cyl,←actual_round_transformed_metric_arbitrary,
      frameTwoEval_axes]
  have G : ∀ v q, Inverse.cylinderMetric (N^2) a (Real.sin θ) v q=
      D*frameTwoEval (g x) (rankOne T L D v) (rankOne T L D q) := by
    intro v q
    rw [←cyl,←AV,←AV]
    change frameTwoEval (registeredAngleD U t x • (A.transpose*g x*A)) v q=_
    rw [actual_round_frame_eval_real_scale,frameTwoEval_pull,dU]
  have p10 := actual_written_selfDual_zero_from_real P (registeredAngleFirst U Φ F H w t) x p1d p1
  have forig := actual_sZero_stationary_old_Maxwell_inverse U Φ F H w x (β:ℂ) U0 hp normW p10
  have given (v q : vector4) : actualWrittenComplexEval (F x) v q=
      (β:ℂ)*(U x/star (U x))*Inverse.cylinderSelfDual a (Real.sin θ)
        (Inverse.invCylinder r a (Real.cos θ) (Real.sin θ) v)
        (Inverse.invCylinder r a (Real.cos θ) (Real.sin θ) q) := by
    rw [forig,actual_written_complex_eval_scale,actual_written_complex_eval_pull,BV,BV]
    rw [actual_round_transformed_complex_same_cylinder P (registeredAngleSecond U H w t) x
      (N^2) a (Real.sin θ) (sq_pos_of_pos np).ne' sp M p2 p2d]
  have circle := Real.sin_sq_add_cos_sq θ
  have old := Inverse.exact_kn_self_dual r a (Real.cos θ) (Real.sin θ) β rp circle
    (U x) cD cn (actualWrittenComplexEval (F x)) given
  intro v q
  refine ⟨Inverse.actual_original_metric_after_inverse (sq_pos_of_pos np) rp circle _ G v q,
    old v q,?_⟩
  rw [old,u]
  exact Inverse.exact_real_kn_field rp v q

#print axioms actual_round_matrix_inverse_vector
#print axioms actual_round_original_ur_rank_metric_Maxwell
end
end EMClassification.Tod3.Recovery