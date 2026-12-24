import integration_tod3.RecoveryActualMPMollifiedAnnulus

/-! At every real inner puncture the same positive harmonic
development has an O(r⁻²) derivative, produced from its actual
flux, nonnegative spherical mean and physical shrinking balls. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 650000 in
theorem actual_MP_true_inner_pole_flux_and_gradient
    {I : Type*} [Fintype I] (p : I→SpaceModel) (inj : Injective p)
    (V : SpaceModel→ℝ) (V2 : ContDiffOn ℝ 2 V ((range p)ᶜ))
    (ΔV : ∀ x∉range p,actualMPWrittenLaplacian V x=0)
    (PV : ∀ x∉range p,0<V x)
    (endV : ∀ i,Tendsto V (𝓝[≠] p i) atTop) :
    ∃ (δ : ℝ) (m A C : I→ℝ),0<δ ∧
      (∀ i,0<m i ∧ 0<C i) ∧
      (∀ i (r : ℝ),0 < r → r < δ →
        actualMPOuterRadialFlux V (p i) r = -4*Real.pi*m i ∧
        actualMPSphericalMean V (p i) r=A i+(4*Real.pi*m i)/r) ∧
      ∀ i x,0 < ‖x-p i‖ → ‖x-p i‖ < δ →
        ‖fderiv ℝ V x‖≤C i/‖x-p i‖^2 := by
  obtain ⟨d,d0,m,A,m0,flux⟩ :=
    actual_MP_true_inner_charges_from_same_harmonic_function p inj V V2 ΔV endV
  obtain ⟨e,e0,separate⟩ := actual_MP_finite_center_separation p inj
  obtain ⟨K,K0,D⟩ := actual_MP_bump_derivative_uniform_scale
  let δ := min (d/3) (min e 1)
  have δ0 : 0<δ := lt_min (by positivity) (lt_min e0 (by norm_num))
  have de : δ≤e := (min_le_right _ _).trans (min_le_left _ _)
  have d1 : δ≤1 := (min_le_right _ _).trans (min_le_right _ _)
  have dd : δ≤d/3 := min_le_left _ _
  let B : I→ℝ := fun i=>4*Real.pi*m i
  have B0 (i : I) : 0<B i := by unfold B; positivity [Real.pi_pos,m0 i]
  let L : I→ℝ := fun i=>(63/24:ℝ)*|A i|+(15/8)*B i
  have L0 (i : I) : 0<L i := by unfold L; positivity [B0 i]
  let C : I→ℝ := fun i=>K*64^4*L i
  refine ⟨δ,m,A,C,δ0,fun i=>⟨m0 i,by unfold C; positivity [L0 i]⟩,?_ ,?_⟩
  · intro i r r0 hr
    exact flux i r r0 (by linarith only [hr,dd,d0])
  · intro i x r0 rd
    let r := ‖x-p i‖
    let ρ := r/64
    let S := actualMPClosedAnnulus (p i) (r/2) (2*r)
    have hρ : 0<ρ := by unfold ρ; positivity
    have Eρ : 64*ρ=r := by unfold ρ; ring
    have sep : ∀ j k,j≠k → 8*δ≤dist (p j) (p k) :=
      fun j k h=>(mul_le_mul_of_nonneg_left de (by norm_num)).trans (separate j k h)
    have SO : S⊆(range p)ᶜ := by
      intro y hy
      change y∉range p
      rintro ⟨j,rfl⟩
      change ‖p j-p i‖∈Icc (r/2) (2*r) at hy
      by_cases jI : j=i
      · subst j
        have H := hy.1
        rw [sub_self,norm_zero] at H
        linarith only [H,r0]
      · have H := sep j i jI
        rw [dist_eq_norm] at H
        linarith only [H,hy.2,rd,δ0]
    have Vc : ContinuousOn V S := V2.continuousOn.mono SO
    have Sc := actual_MP_closed_annulus_is_compact (p i) (r/2) (2*r)
    have meas : (∫ y in S,|V y|)≤L i*r^2 := by
      apply actual_MP_inner_annular_L1_from_positive_mean V (p i) r (A i) (B i)
        r0 (rd.le.trans d1) (B0 i).le Vc (fun y hy=>(PV y (SO hy)).le)
      intro t ht
      exact (flux i t (by linarith only [ht.1,r0]) (by linarith only [ht.2,rd,dd,d0])).2
    have balls : ∀ z∈ball x ρ,closedBall z ρ⊆S := by
      intro z hz y hy
      have hz' : dist z x < ρ := hz
      have hy' : dist y z≤ρ := hy
      have ty := (dist_triangle y z x).trans (add_le_add hy' hz'.le)
      have q1 := dist_triangle x y (p i)
      have q2 := dist_triangle y x (p i)
      rw [dist_comm x y,dist_eq_norm x (p i),dist_eq_norm y (p i)] at q1
      rw [dist_eq_norm y (p i),dist_eq_norm x (p i)] at q2
      change r≤dist y x+‖y-p i‖ at q1
      change ‖y-p i‖≤dist y x+r at q2
      exact ⟨by linarith only [q1,ty,Eρ,hρ],by linarith only [q2,ty,Eρ,hρ]⟩
    have reg : ∀ z∈ball x ρ,∀ t∈Ioo (0:ℝ) ρ,actualMPSphericalMean V z t=4*Real.pi*V z := by
      intro z hz
      have hz' : dist z x<ρ := hz
      have Aρ : ∀ j k,j≠k → 8*ρ≤dist (p j) (p k) := fun j k h=>
        (by linarith only [Eρ,hρ,rd] : 8*ρ≤8*δ).trans (sep j k h)
      have X : ∀ j,8*ρ≤dist (p j) z := by
        intro j
        by_cases q : j=i
        · subst j
          have Q := dist_triangle (p i) z x
          rw [dist_comm (p i) x,dist_eq_norm x (p i)] at Q
          change r≤dist (p i) z+dist z x at Q
          linarith only [Q,hz',Eρ,hρ]
        · have Q := dist_triangle (p j) z (p i)
          have R := dist_triangle z x (p i)
          rw [dist_comm z (p i),dist_eq_norm x (p i)] at R
          change dist (p i) z≤dist z x+r at R
          rw [dist_comm z (p i)] at Q
          linarith only [Q,R,sep j i q,hz',Eρ,hρ,rd]
      exact actual_MP_mean_value_at_regular_center_with_quantified_radius p z ρ hρ Aρ X V V2 ΔV
    have Q : (Real.sqrt (L i*r^2))^2=L i*r^2 :=
      Real.sq_sqrt (mul_nonneg (L0 i).le (sq_nonneg r))
    have e : (∫ y in S,|V y|)≤(Real.sqrt (L i*r^2))^2 := Q.symm ▸ meas
    have H := actual_MP_norm_gradient_paid_by_same_annulus V (p i) x (Real.sqrt (L i*r^2))
      ρ K hρ S Sc Vc balls reg D e rfl
    rw [Q] at H
    have rP : 0<r := r0
    change ‖fderiv ℝ V x‖≤C i/r^2
    convert H using 1
    unfold C ρ
    field_simp [rP.ne']

#print axioms actual_MP_true_inner_pole_flux_and_gradient
end
end EMClassification.Tod3.Recovery

