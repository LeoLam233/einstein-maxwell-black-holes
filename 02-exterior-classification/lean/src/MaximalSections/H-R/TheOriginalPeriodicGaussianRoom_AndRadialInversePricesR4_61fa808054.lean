import C30RSeatEndsThePhysicalInverseRadialSlotOfANormalizedGaussianOrdinaryEndIsTwoKappaTimesItsOwnRadiusWithUniformQuadraticRemainderForEveryMaterialTimeAndNegativeGravityWouldMakeItTimelikeR3

namespace EMClassification.Tod4
open Set Filter Function Topology Metric Matrix C30RSeatEnds WedgeEdge
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open ClassificationInput
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The lower bound uses the true two-by-two screen, in its recorded
coordinate norm. The adjugate argument (trace times the form minus
determinant times the Euclidean square is the norm square of its
matrix action) avoids a second diagonalizing angular chart. -/
private theorem c30rTod5_the_positive_screen_trace_of_its_inverse_controls_the_same_written_two_columns
    (p q s A:ℝ) (P:0<p) (D:0<gncScreenDet p q s) (Ap:0<A)
    (bound:(p+s)/gncScreenDet p q s≤A) (u:ℝ×ℝ) :
    A⁻¹*‖u‖^2≤p*u.1^2+2*q*u.1*u.2+s*u.2^2 := by
  let B := p*u.1^2+2*q*u.1*u.2+s*u.2^2
  let d := gncScreenDet p q s
  have b0 : 0≤B := by
    have id : p*B=(p*u.1+q*u.2)^2+d*u.2^2 := by dsimp [B,d,gncScreenDet];ring
    have e : 0≤p*B := by rw [id];exact add_nonneg (sq_nonneg _) (mul_nonneg D.le (sq_nonneg _))
    by_contra! hlo
    exact (not_lt_of_ge e) (mul_neg_of_pos_of_neg P hlo)
  have q1 : ‖u‖^2≤u.1^2+u.2^2 := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    rcases le_total |u.1| |u.2| with a|a
    · rw [max_eq_right a,sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left a,sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have q2 : d*(u.1^2+u.2^2)≤(p+s)*B := by
    dsimp only [B,d,gncScreenDet]
    nlinarith only [sq_nonneg (p*u.1+q*u.2),sq_nonneg (q*u.1+s*u.2)]
  have q3 : (u.1^2+u.2^2)≤((p+s)/d)*B := by
    rw [show ((p+s)/d)*B=(p+s)*B/d by ring]
    apply (le_div_iff₀ (show 0<d from D)).mpr
    exact (mul_comm _ _).le.trans q2
  have h:=q1.trans (q3.trans (mul_le_mul_of_nonneg_right bound b0))
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ Ap).mpr (h.trans_eq (mul_comm _ _))

/-- On a genuine normalized periodic Gaussian arm a single smaller disk
and a single positive physical radius bound its six actual slots, give
an angular coercivity constant, and pay the inverse radial coefficient
used by the physical power clock. These bounds hold at all original
material times, not merely on a fundamental-period slice. -/
theorem c30rTod5_the_one_original_normalized_periodic_gaussian_room_pays_all_its_clock_and_screen_coefficient_prices_on_one_smaller_genuine_disk
    (H:ClassificationInput (M:=M) (S:=S)) (X:(ℝ×(ℝ×(ℝ×ℝ)))→M)
    (κ T a δ:ℝ) (O:Set (ℝ×ℝ)) (Tp:0<T) (δp:0<δ) (Oo:IsOpen O) (b:ℝ×ℝ) (bo:b∈O)
    (field:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X κ T a δ O) :
    let K:=actualSingleNullCollarRead
    let Y:=X∘K
    let g:=restMassActualNativeSpacetimeTensorPull Y H.g
    let f:=gncActualNormalizedRadialQuotient
      (fun z=>gncActualNormalizedRadialQuotient (fun w=>g w 0 0) z+2*κ)
    let h₂:=gncActualNormalizedRadialQuotient (fun z=>g z 0 2)
    let h₃:=gncActualNormalizedRadialQuotient (fun z=>g z 0 3)
    let p:=fun z=>g z 2 2;let q:=fun z=>g z 2 3;let s:=fun z=>g z 3 3
    ∃ wAng>0, Metric.closedBall b wAng⊆O ∧ ∃ ρ>0,ρ≤δ ∧ ∃ A≥1,
    ∀ z:SpaceTimeModel,(K z).1∈Ioo (0:ℝ) ρ→(K z).2.2∈Metric.ball b wAng→
      let r:=axisRead 1 z
      PhysicalRegularAt Y z ∧ 0<gncScreenDet (p z) (q z) (s z) ∧
      g z=gncMetricMat (r*(-2*κ+r*f z)) (r*h₂ z) (r*h₃ z) (p z) (q z) (s z) ∧
      (∀ i j,|gncMetricMat (f z) (h₂ z) (h₃ z) (p z) (q z) (s z) i j|≤A) ∧
      |gncActualRadialQuadratic (f z) (h₂ z) (h₃ z) (p z) (q z) (s z)|≤A ∧
      ∀ u:ℝ×ℝ,A⁻¹*‖u‖^2≤p z*u.1^2+2*q z*u.1*u.2+s z*u.2^2 := by
  intro K Y g f h₂ h₃ p q s
  let W:=K ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))
  obtain ⟨field0,norm,_,_,_⟩:=field
  obtain ⟨_,_,_,regular,gs,_,_,_,_,per⟩:=field0
  obtain ⟨fc,hc,kc,repr,screen,period⟩:=norm
  have P : ContinuousOn p W := (gs 2 2).continuousOn
  have Q : ContinuousOn q W := (gs 2 3).continuousOn
  have S : ContinuousOn s W := (gs 3 3).continuousOn
  let d := fun z=>gncScreenDet (p z) (q z) (s z)
  let tr := fun z=>(p z+s z)/d z
  let L := fun z=>gncActualRadialQuadratic (f z) (h₂ z) (h₃ z) (p z) (q z) (s z)
  have dc : ContinuousOn d W := (P.mul S).sub (Q.pow 2)
  have nz : ∀ z∈W,d z≠0 := fun z Z=>(screen z Z).2.ne'
  have tc : ContinuousOn tr W := (P.add S).div dc nz
  have LC : ContinuousOn L W := ((fc.continuousOn.neg).sub
    (hc.continuousOn.mul (((Q.mul kc.continuousOn).sub (S.mul hc.continuousOn)).div dc nz))).sub
    (kc.continuousOn.mul (((Q.mul hc.continuousOn).sub (P.mul kc.continuousOn)).div dc nz))
  let B := fun z=>|f z|+|h₂ z|+|h₃ z|+|p z|+|q z|+|s z|+|tr z|+|L z|
  have BC : ContinuousOn B W :=
    (((((((fc.continuousOn.abs.add hc.continuousOn.abs).add kc.continuousOn.abs).add
      P.abs).add Q.abs).add S.abs).add tc.abs).add LC.abs)
  have BP : ∀ z∈W,B (z+T • eAxis 0)=B z := by
    intro z hz
    have e : g (z+T • eAxis 0)=g z := (per z hz).1
    obtain ⟨v,w,l⟩:=period z hz
    change f (z+T • eAxis 0)=f z at v
    change h₂ (z+T • eAxis 0)=h₂ z at w
    change h₃ (z+T • eAxis 0)=h₃ z at l
    simp only [B,L,tr,d,p,q,s,e,v,w,l]
  obtain ⟨η,ηp,wAng,wAngp,om,whole,_⟩:=
    the_actual_signed_material_Gaussian_end_itself_has_one_smaller_angular_disk_with_uniform_periodic_bounds_and_linear_near_horizon_convergence_of_every_native_word_at_all_real_times
      δ T δp Tp O Oo b bo
  obtain ⟨a₀,price⟩:=whole B BC BP
  let A := 1+|a₀|
  have A₁ : 1≤A := le_add_of_nonneg_right (abs_nonneg _)
  refine ⟨wAng,wAngp,om,min η δ,lt_min ηp δp,min_le_right _ _,A,A₁,?_⟩
  intro z rz zb r
  have base : z∈W := ⟨⟨(neg_lt_zero.mpr δp).trans rz.1,rz.2.trans_le (min_le_right _ _)⟩,
    mem_univ _,om (Metric.ball_subset_closedBall zb)⟩
  have u : |B z|≤a₀ :=
    price z ⟨⟨(neg_lt_zero.mpr ηp).trans rz.1,rz.2.trans_le (min_le_left _ _)⟩,mem_univ _,zb⟩
  have Bp : B z≤A := (le_abs_self _).trans (u.trans ((le_abs_self _).trans (by dsimp only [A]; linarith)))
  have scalar : |f z|≤A ∧ |h₂ z|≤A ∧ |h₃ z|≤A ∧ |p z|≤A ∧ |q z|≤A ∧ |s z|≤A ∧ |tr z|≤A ∧ |L z|≤A := by
    dsimp only [B] at Bp
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      linarith only [Bp,abs_nonneg (f z),abs_nonneg (h₂ z),abs_nonneg (h₃ z),abs_nonneg (p z),abs_nonneg (q z),abs_nonneg (s z),abs_nonneg (tr z),abs_nonneg (L z)]
  obtain ⟨fB,hB,kB,pB,qB,sB,tB,LB⟩:=scalar
  have AA : 0≤A := zero_le_one.trans A₁
  have pd := screen z base
  refine ⟨(regular z base).1,pd.2,(repr base).symm,?_,LB,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [gncMetricMat,fB,hB,kB,pB,qB,sB,A₁,AA]
  · intro v
    exact c30rTod5_the_positive_screen_trace_of_its_inverse_controls_the_same_written_two_columns
      (p z) (q z) (s z) A pd.1 pd.2 (zero_lt_one.trans_le A₁) ((le_abs_self _).trans tB) v

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_one_original_normalized_periodic_gaussian_room_pays_all_its_clock_and_screen_coefficient_prices_on_one_smaller_genuine_disk
