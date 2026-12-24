import TOD4_SCHAUDER_NEWTON_ACTUAL_REGULAR_MASS_R4
import TOD4_SCHAUDER_NEWTON_ACTUAL_REFLECTION_R3

/-! Exact regularized Hessian mass in each slot. The radial
trace separates into I/3 by physical signed permutations. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNewton_regular_hessian_continuous (t : ℝ) (ht : 0<t) (i j : Ix3) :
    Continuous (fun x=>graphNewtonRegularHessian t x i j) := by
  let P (k : Ix3) : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) k
  have C (p : ℝ) : Continuous (fun x : SpaceModel=>(graphNewtonQ x+t)^p) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (actualNewtonRegular_q_rpow t ht x p).continuousAt
  have a : Continuous (fun x : SpaceModel=>(graphNewtonQ x+t)^(-(3/2):ℝ)*(if i=j then 1 else 0)) :=
    (C _).mul continuous_const
  have b : Continuous (fun x : SpaceModel=>3*(graphNewtonQ x+t)^(-(5/2):ℝ)*x i*x j) :=
    ((continuous_const.mul (C _)).mul (P i).continuous).mul (P j).continuous
  exact continuous_const.mul (a.sub b)

theorem actualNewton_regular_hessian_signed_perm
    (t : ℝ) (σ : Equiv.Perm Ix3) (e : Ix3→ℝ) (he : ∀ i,e i^2=1)
    (x : SpaceModel) (i j : Ix3) :
    graphNewtonRegularHessian t (graphSignedPermIsometry σ e he x) i j =
      (e i*e j)*graphNewtonRegularHessian t x (σ i) (σ j) := by
  have hn : graphNewtonQ (graphSignedPermIsometry σ e he x)=graphNewtonQ x := by
    simp only [graphNewtonQ_norm,LinearIsometryEquiv.norm_map]
  unfold graphNewtonRegularHessian
  rw [hn,graphSignedPermIsometry_slot,graphSignedPermIsometry_slot]
  by_cases h : i=j
  · subst j
    have hE : e i*e i=1 := by rw [←pow_two,he]
    have hV : 3*(graphNewtonQ x+t)^(-(5/2):ℝ)*(e i*x (σ i))*(e i*x (σ i)) =
        3*(graphNewtonQ x+t)^(-(5/2):ℝ)*x (σ i)*x (σ i) := by
      calc
        _ = (e i*e i)*(3*(graphNewtonQ x+t)^(-(5/2):ℝ)*x (σ i)*x (σ i)) := by ring
        _ = _ := by rw [hE,one_mul]
    simp only [ite_true,mul_one,hE,hV,one_mul]
  · simp only [h,σ.injective.ne h,ite_false,mul_zero,zero_sub]
    ring

theorem actualNewton_regular_hessian_ball_slot_mass
    (t R : ℝ) (ht : 0<t) (hR : 0<R) (i j : Ix3) :
    (∫ x in graphNewtonAnnulus 0 R,graphNewtonRegularHessian t x i j)=
      (if i=j then (1/3:ℝ) else 0)*graphNewtonRegularBallMass t R := by
  by_cases h : i=j
  · subst j
    let C := fun k : Ix3=>∫ x in graphNewtonAnnulus 0 R,graphNewtonRegularHessian t x k k
    have cEq (k : Ix3) : C k=C 0 := by
      let σ := Equiv.swap k 0
      let e : Ix3→ℝ := fun _=>1
      have he : ∀ x,e x^2=1 := by intro x; norm_num [e]
      have I := actualNewton_radialIntegral_perm σ e he 0 R (fun x=>graphNewtonRegularHessian t x k k)
      have hr : (fun x=>graphNewtonRegularHessian t (graphSignedPermIsometry σ e he x) k k) =
          (fun x=>graphNewtonRegularHessian t x 0 0) := by
        funext x
        rw [actualNewton_regular_hessian_signed_perm]
        simp [σ,e]
      change (∫ x in graphNewtonAnnulus 0 R,graphNewtonRegularHessian t (graphSignedPermIsometry σ e he x) k k)=
        C k at I
      rw [hr] at I
      exact I.symm
    have iOn (k : Ix3) : IntegrableOn (fun x=>graphNewtonRegularHessian t x k k) (graphNewtonAnnulus 0 R) :=
      (actualNewton_regular_hessian_continuous t ht k k).continuousOn.integrableOn_compact
        (graphNewtonAnnulus_compact 0 R)
    have hM := actualNewton_regular_mass_closed_ball t R ht hR
    change (∫ x in graphNewtonAnnulus 0 R,∑ k : Ix3,graphNewtonRegularHessian t x k k)=_ at hM
    rw [integral_finsetSum _ (fun k _=>iOn k)] at hM
    change (∑ k : Ix3,C k)=_ at hM
    simp only [cEq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hM
    change C i=(if i=i then (1/3:ℝ) else 0)*graphNewtonRegularBallMass t R
    rw [cEq]
    simp
    linarith only [hM]
  · let e : Ix3→ℝ := fun k=>if k=i then -1 else 1
    have he : ∀ k,e k^2=1 := by
      intro k
      by_cases hi : k=i <;> norm_num [e,hi]
    have I := actualNewton_radialIntegral_perm (Equiv.refl Ix3) e he 0 R
      (fun x=>graphNewtonRegularHessian t x i j)
    have hr : (fun x=>graphNewtonRegularHessian t (graphSignedPermIsometry (Equiv.refl Ix3) e he x) i j) =
        (fun x=> -graphNewtonRegularHessian t x i j) := by
      funext x
      rw [actualNewton_regular_hessian_signed_perm]
      simp [e,Ne.symm h]
    change (∫ x in graphNewtonAnnulus 0 R,graphNewtonRegularHessian t
      (graphSignedPermIsometry (Equiv.refl Ix3) e he x) i j)=_ at I
    rw [hr,integral_neg] at I
    change -(∫ x in graphNewtonAnnulus 0 R,graphNewtonRegularHessian t x i j)=
      ∫ x in graphNewtonAnnulus 0 R,graphNewtonRegularHessian t x i j at I
    simp only [h,ite_false,zero_mul]
    linarith only [I]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_regular_hessian_continuous
#print axioms EMClassification.Tod4.actualNewton_regular_hessian_ball_slot_mass