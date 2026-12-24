import TOD4_GRAPH_ACTUAL_OUTER_SAME_PHYSICAL_CAP_FIRST_HEIGHT_RATE_R4
import integration_tod3.RestActualExteriorJetCutBridge

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.SpinClifford Tod3.SpinWeak Tod3.RestNewton
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- The two literal projective expressions of the original optical data
control the difference between the contact cap and the optical lapse.
The bounded angular/twist price is used at this same radius. -/
theorem c30rTod5_the_true_outer_projective_slots_bound_their_actual_cap_minus_optical_lapse
    (Λ p b u A B:ℝ)(L:1≤Λ)(p₀:0≤p)(u₀:0≤u)(uA:u≤A)(bB:b^2≤B*Λ)
    (read:Λ^2=p^2+b^2+u-1):
    |(p+1-u/2)-Λ|≤B+2+3*A/2:=by
  have Lp:0<Λ:=zero_lt_one.trans_le L
  have Ap:0≤A:=u₀.trans uA
  have t:|b^2+u-1|≤b^2+u+1:=by
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_one,abs_of_nonneg (add_nonneg (sq_nonneg b) u₀)]
  have w:|(Λ-p)*(Λ+p)|≤(B+A+1)*Λ:=by
    have h:(Λ-p)*(Λ+p)=b^2+u-1:=by nlinarith only [read]
    rw [h]
    calc
      _≤b^2+u+1:=t
      _≤B*Λ+A+1:=by linarith only [bB,uA]
      _≤(B+A+1)*Λ:=by
        have x:=mul_le_mul_of_nonneg_right L (add_nonneg Ap zero_le_one)
        nlinarith only [x]
  rw [abs_mul,abs_of_nonneg (add_nonneg Lp.le p₀)] at w
  have gap:|Λ-p|≤B+A+1:=by
    apply le_of_mul_le_mul_right _ Lp
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right p₀) (abs_nonneg _)).trans w
  have gap':|p-Λ|≤B+A+1:=by rwa [abs_sub_comm] at gap
  calc
    _=|(p-Λ)+(1-u/2)|:=by congr 1;ring
    _≤|p-Λ|+|1-u/2|:=abs_add_le _ _
    _≤B+2+3*A/2:=by
      have h:|1-u/2|≤1+u/2:=by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_one,abs_of_nonneg (by positivity : 0≤u/2)]
      linarith only [gap',h,uA]

/-- On the original harmonic tail, the weak height decay is an output of
the same contact inequality and its true optical covector. In particular,
the constant removed here belongs to this very height. The mass-dependent
lower rate for the optical lapse changes neither the original radius nor
the height, metric, field, or Killing clock. -/
theorem c30rTod5_the_same_original_unscaled_optical_contact_height_owns_its_native_constant_first_jet_and_pressure_decay
    (v Λ p b u m N w σ:SpaceModel→ℝ) (G:SpaceModel→Matrix Ix3 Ix3 ℝ)
    (V raised θ:SpaceModel→Ix3→ℝ) (R κ A B K T:ℝ)
    (R₁:1≤R)(κp:0<κ)(A₀:0≤A)(B₀:0≤B)(K₀:0≤K)(T₀:0≤T)
    (sv:ContDiffOn ℝ ∞ v {x:SpaceModel|R<‖x‖})
    (endSlots:∀ x:SpaceModel,R<‖x‖→
      1≤Λ x ∧ ‖x‖/κ≤Λ x ∧ 0≤p x ∧ 0≤u x ∧ u x≤A ∧ (b x)^2≤B*Λ x ∧
      (Λ x)^2=(p x)^2+(b x)^2+u x-1 ∧ m x=p x+1-u x/2)
    (graphSlots:∀ x:SpaceModel,R<‖x‖→
      0<w x ∧ N x=Λ x*w x ∧ N x≤m x ∧
      (∀ i j,G x i j=G x j i) ∧ (∀ a:Ix3→ℝ,0≤a ⬝ᵥ (G x *ᵥ a)) ∧
      (∀ i,0<G x i i) ∧ (∀ i,G x i i≤K/‖x‖^2) ∧ G x *ᵥ raised x=V x ∧
      (1-V x ⬝ᵥ raised x)*(w x)^2=1 ∧ (1/8:ℝ)≤σ x ∧
      (∀ i,|θ x i|≤T*‖x‖^(-(3/2):ℝ)) ∧
      (∀i,V x i=σ x*((fderiv ℝ v x) (endUnitAxis i)+θ x i))) :
    (∃vInf:ℝ,RestActualExteriorFirstJetRate (fun x=>v x-vInf) (1/2:ℝ)) ∧
    ∃ M≥0,∀ x:SpaceModel,R<‖x‖→
      0≤w x-1 ∧ w x-1≤M/‖x‖ ∧ 0≤V x ⬝ᵥ raised x ∧ V x ⬝ᵥ raised x≤2*M/‖x‖:=by
  let A₁:=B+2+3*A/2
  let d:=κ/2
  let K₁:=3*(8*Real.sqrt (4*K*(d*A₁))+T)
  have Rp:0<R:=zero_lt_one.trans_le R₁
  have A₁p:0≤A₁:=by dsimp only [A₁];positivity
  have dp:0<d:=half_pos κp
  have K₁p:0≤K₁:=by dsimp only [K₁];positivity
  have pay(x:SpaceModel)(hx:R<‖x‖):
      ‖fderiv ℝ v x‖≤K₁*‖x‖^(-(3/2):ℝ) ∧
      0≤w x-1 ∧ w x-1≤κ*A₁/‖x‖ ∧ 0≤V x ⬝ᵥ raised x ∧
      V x ⬝ᵥ raised x≤2*(κ*A₁)/‖x‖:=by
    obtain ⟨L,lr,p₀,u₀,uA,bB,law,mr⟩:=endSlots x hx
    obtain ⟨wp,nr,ncap,sy,pos,diag,gd,ra,pre,sc,th,vr⟩:=graphSlots x hx
    have rx:0<‖x‖:=Rp.trans hx
    have gap:|m x-Λ x|≤A₁:=by
      rw [mr]
      exact c30rTod5_the_true_outer_projective_slots_bound_their_actual_cap_minus_optical_lapse
        (Λ x) (p x) (b x) (u x) A B L p₀ u₀ uA bB law
    let q:=V x ⬝ᵥ raised x
    have q₀:0≤q:=by
      have h:=pos (raised x)
      rw [ra,dotProduct_comm] at h
      exact h
    have ws:1≤(w x)^2:=by
      have h:=mul_le_mul_of_nonneg_right (sub_le_self (1:ℝ) q₀) (sq_nonneg (w x))
      rw [pre,one_mul] at h
      exact h
    have wo:1≤w x:=by
      by_contra h
      have no:0<(1-w x)*(1+w x):=mul_pos (sub_pos.mpr (lt_of_not_ge h)) (add_pos zero_lt_one wp)
      nlinarith only [no,ws]
    have sq:(1-(Real.sqrt q)^2)*(w x)^2=1:=by rw [Real.sq_sqrt q₀];exact pre
    obtain ⟨w₀,wB,qB,_⟩:=actualGraph_outer_velocity_from_same_lapse_bound
      (Λ x) (m x) (N x) (w x) (Real.sqrt q) ‖x‖ κ A₁ rx κp lr A₁p gap wo
      (Real.sqrt_nonneg _) sq nr ncap
    rw [Real.sq_sqrt q₀] at qB
    have dl:‖x‖/2≤d*Λ x:=by
      calc
        _=d*(‖x‖/κ):=by dsimp only [d];field_simp [κp.ne'] <;> ring
        _≤_:=mul_le_mul_of_nonneg_left lr dp.le
    have dm:|d*m x-d*Λ x|≤d*A₁:=by
      rw [←mul_sub,abs_mul,abs_of_pos dp]
      exact mul_le_mul_of_nonneg_left gap dp.le
    have dn:d*N x=(d*Λ x)*w x:=by rw [nr];ring
    refine ⟨?_,w₀,wB,q₀,?_⟩
    · exact actualOuter_same_lapse_cap_pays_same_height_gradient
        x v (G x) (V x) (raised x) (θ x) (d*Λ x) (d*m x) (d*N x) (w x) (σ x) (d*A₁) K T
        rx dl dm (mul_nonneg dp.le A₁p) K₀ T₀ wo dn (mul_le_mul_of_nonneg_left ncap dp.le)
        sy pos diag gd ra pre sc th vr
    · exact qB.trans_eq (by ring)
  let e:=endUnitAxis (0:Ix3)
  let e':=endUnitAxis (1:Ix3)
  have eNorm:∀i:Ix3,‖endUnitAxis i‖=1:=by
    intro i
    rw [endUnitAxis_basis]
    exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i
  have orth:inner ℝ e e'=0:=by
    change inner ℝ (endUnitAxis (0:Ix3)) (endUnitAxis (1:Ix3))=0
    rw [endUnitAxis_basis,endUnitAxis_basis]
    exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.2 (by decide:(0:Ix3)≠1)
  obtain ⟨vInf,small⟩:=actualGraph_outer_height_uniform_limit_from_original_gradient v R K₁ Rp K₁p
    (sv.of_le (by simp)) (fun x hx=>(pay x hx).1) e e' (eNorm _) (eNorm _) orth
  let R':=max (2*R) (R+1)
  let B':=K₁/(1/2)+6*K₁/(2:ℝ)^(-(3/2):ℝ)
  let M':=max K₁ B'
  have R's:R<R':=(lt_add_one _).trans_le (le_max_right _ _)
  refine ⟨⟨vInf,R',M',K₁p.trans (le_max_left _ _),?_,?_⟩,⟨κ*A₁,mul_nonneg κp.le A₁p,?_⟩⟩
  · intro x hx
    have B:|v x-vInf|≤B'*‖x‖^(-(1/2):ℝ):=by simpa only [Real.norm_eq_abs] using small x hx
    exact B.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg x) _))
  · intro x hx i
    have hR:R<‖x‖:=R's.trans hx
    have op:IsOpen {y:SpaceModel|R<‖y‖}:=isOpen_lt continuous_const continuous_norm
    have smooth: DifferentiableAt ℝ v x:=(sv.contDiffAt (op.mem_nhds hR)).differentiableAt (by simp)
    change |(fderiv ℝ (fun y=>v y-vInf) x) (endUnitAxis i)|≤M'*‖x‖^(-(1/2:ℝ)-1)
    rw [(smooth.hasFDerivAt.sub_const vInf).fderiv,←Real.norm_eq_abs]
    calc
      _≤‖fderiv ℝ v x‖*‖endUnitAxis i‖:=(fderiv ℝ v x).le_opNorm _
      _≤K₁*‖x‖^(-(3/2):ℝ):=by rw [eNorm,mul_one];exact (pay x hR).1
      _≤_:=by
        rw [show (-(1/2:ℝ)-1)=-(3/2:ℝ) by norm_num]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg x) _)
  · intro x hx
    exact (pay x hx).2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_outer_projective_slots_bound_their_actual_cap_minus_optical_lapse
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_unscaled_optical_contact_height_owns_its_native_constant_first_jet_and_pressure_decay
