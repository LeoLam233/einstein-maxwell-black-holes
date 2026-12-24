import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_PHYSICAL_HALF_CONE_R2

/-! A uniform causal clock bounds the same principal null component
on either side of the true horizon, without a polar-coordinate
constant. The estimate does not require a positive Δ. -/
namespace EMClassification.KNConverse
noncomputable section
set_option autoImplicit false

theorem kn_actual_collar_radial_margin_and_clock_price
    (P:Parameters) (r:ℝ) (R:3*P.M/4<r) (n:Fin 3→ℝ) :
    let A:=radialA P r
    let δ:=radialDelta P r
    let s:=1-n 2^2
    let σ:=wholeSphereSigma A P.spin n
    (3*P.M/4)^2≤σ ∧ 0<σ ∧ σ≤2*A-δ-P.spin^2*s := by
  intro A δ s σ
  have r0 : 0<r := by linarith only [P.mass_pos,R]
  have c0 : 0<3*P.M/4 := by linarith only [P.mass_pos]
  have K : (3*P.M/4)^2≤r^2 := pow_le_pow_left₀ c0.le R.le 2
  have V : r^2≤σ := by
    unfold σ wholeSphereSigma A radialA
    nlinarith only [mul_nonneg (sq_nonneg P.spin) (sq_nonneg (n 2))]
  have D : 0≤2*P.M*r-P.charge^2 := by
    nlinarith only [P.subextreme,sq_nonneg P.spin,
      mul_pos P.mass_pos (show 0<2*r-P.M by linarith only [P.mass_pos,R])]
  refine ⟨K.trans V,(sq_pos_of_pos r0).trans_le V,?_⟩
  have E : 2*A-δ-P.spin^2*s=σ+(2*P.M*r-P.charge^2) := by
    simp only [A,δ,s,σ,radialA,radialDelta,wholeSphereSigma]
    ring
  rw [E]
  linarith only [D]

theorem kn_actual_whole_sphere_principal_clock_component_bound
    (P:Parameters) (ε r:ℝ) (e:ε^2=1) (R:3*P.M/4<r)
    (n:Fin 3→ℝ) (v:KNModelVelocity) (future:0<v.1.1-ε*v.1.2)
    (causal:wholeSphereKNSignedCollarMetric (radialA P r) P.spin (radialDelta P r) ε n v v≤0) :
    0≤wholeSphereKNeta P.spin n v ∧
      wholeSphereKNeta P.spin n v≤2*(v.1.1-ε*v.1.2) := by
  let A:=radialA P r
  let δ:=radialDelta P r
  let s:=1-n 2^2
  let σ:=wholeSphereSigma A P.spin n
  let h:=wholeSphereKNeta P.spin n v
  let J:=wholeSphereKNAngularPart A P.spin n v v
  let Q:=v.2 0^2+v.2 1^2+v.2 2^2
  have s1 : s≤1 := by dsimp only [s];linarith only [sq_nonneg (n 2)]
  obtain ⟨_,S,G⟩ := kn_actual_collar_radial_margin_and_clock_price P r R n
  change 0<σ at S
  change σ≤2*A-δ-P.spin^2*s at G
  have H : 0≤h := kn_actual_whole_sphere_future_causal_reads_same_principal_half_cone
    P ε r e R n s1 v future causal
  refine ⟨H,?_⟩
  change h≤2*(v.1.1-ε*v.1.2)
  by_cases z:h=0
  · rw [z]
    linarith only [future]
  have hp : 0<h := lt_of_le_of_ne H (Ne.symm z)
  have T := kn_actual_whole_sphere_collar_angular_clock_square A P.spin n v S.ne'
  change J+2*v.1.1*h=(2*A-P.spin^2*s)/σ*h^2+σ*Q at T
  have D : -(δ/σ*h^2)+ε*(h*v.1.2+h*v.1.2)+J≤0 := by
    change -δ/σ*h*h+ε*(h*v.1.2+h*v.1.2)+J≤0 at causal
    simpa only [neg_div,neg_mul,mul_assoc,pow_two] using causal
  have b : (2*A-P.spin^2*s)/σ*h^2-δ/σ*h^2=(2*A-δ-P.spin^2*s)/σ*h^2 := by
    field_simp [S.ne']
    ring
  have K : 1≤(2*A-δ-P.spin^2*s)/σ := (le_div_iff₀ S).2 (by rwa [one_mul])
  have L : h^2≤(2*A-δ-P.spin^2*s)/σ*h^2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right K (sq_nonneg h)
  have RQ : 0≤σ*Q := mul_nonneg S.le (by unfold Q;positivity)
  have Hle : h*h≤2*(v.1.1-ε*v.1.2)*h := by
    calc
      h*h=h^2 := (pow_two h).symm
      _≤(2*A-δ-P.spin^2*s)/σ*h^2 := L
      _≤2*(v.1.1-ε*v.1.2)*h := by linarith only [D,T,b,RQ]
  exact le_of_mul_le_mul_right Hle hp

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_collar_radial_margin_and_clock_price
#print axioms EMClassification.KNConverse.kn_actual_whole_sphere_principal_clock_component_bound
