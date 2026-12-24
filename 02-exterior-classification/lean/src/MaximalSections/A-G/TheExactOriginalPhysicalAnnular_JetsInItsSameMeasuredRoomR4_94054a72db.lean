import C30RTod5TheTrueAnnularCoefficientSlotsAndAnIndependentTrialSlopeGiveOneLiteralJointPrimitiveJetR3

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric ContinuousLinearMap
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

local notation "VData" => SpaceModel
local notation "UData" => (C30RTod5OpticalAnnularSlots→ℝ)

/-- All mixed spatial and independent slope derivative orders are
measured on the same positive optical annular family. After fixing
the order only the derivative constant is allowed to depend on it. -/
theorem c30rTod5_the_same_literal_joint_primitive_keeps_every_fixed_finite_order_of_the_original_profile_before_inserting_the_true_slope
    {I:Type*}(f:I→VData→UData)(a:I→ℝ)(k C:ℝ)(C0:0≤C)(N:ℕ)
    (S:∀i,ContDiffOn ℝ ∞ (f i) (ball (0:VData) 2))
    (B:∀i x,x∈ball (0:VData) 2→∀n≤N,‖iteratedFDeriv ℝ n (f i) x‖≤C):
    let O:=(ball (0:VData) 2)×ˢ(ball (0:VData) 1)
    let P:=fun (i:I) (z:VData×VData)=>c30rTod5WireJointPrimitive k (f i z.1,a i,z.2)
    ∃ D≥1,(∀i,ContDiffOn ℝ ∞ (P i) O) ∧
      ∀i z,z∈O→∀n:ℕ,1≤n→n≤N→‖iteratedFDeriv ℝ n (P i) z‖≤D^n:=by
  intro O P
  let L:=c30rTod5WireJointPrimitive k
  let K:=max 1 C
  let D:=max 1 (‖L‖*K)
  let f₁:VData×VData→L[ℝ]VData:=ContinuousLinearMap.fst ℝ _ _
  let g₁:VData×VData→L[ℝ]VData:=ContinuousLinearMap.snd ℝ _ _
  let H(i:I):VData×VData→UData×(ℝ×VData):=fun z=>(f i (f₁ z),a i,g₁ z)
  have K1:1≤K:=le_max_left _ _
  have D1:1≤D:=le_max_left _ _
  have Ln:∀z:VData×VData,‖f₁ z‖≤‖z‖:=fun _=>le_max_left _ _
  have Lm:∀z:VData×VData,‖g₁ z‖≤‖z‖:=fun _=>le_max_right _ _
  have fa(i:I)(z:VData×VData)(hz:z∈O):ContDiffAt ℝ ∞ (f i) (f₁ z):=
    (S i).contDiffAt (isOpen_ball.mem_nhds hz.1)
  have HS(i:I)(z:VData×VData)(hz:z∈O):ContDiffAt ℝ ∞ (H i) z:=
    ((fa i z hz).comp z f₁.contDiff.contDiffAt).prodMk (contDiffAt_const.prodMk g₁.contDiff.contDiffAt)
  have hF(i:I)(z:VData×VData)(hz:z∈O)(n:ℕ)(n2:n≤N):
      ‖iteratedFDeriv ℝ n (f i∘f₁) z‖≤K:=by
    let W:=f₁ ⁻¹' ball (0:VData) 2
    have Wo:IsOpen W:=isOpen_ball.preimage f₁.continuous
    have zw:z∈W:=hz.1
    have CR:ContDiffAt ℝ ∞ (f i∘f₁) z:=(fa i z hz).comp z f₁.contDiff.contDiffAt
    rw [←iteratedFDerivWithin_eq_iteratedFDeriv Wo.uniqueDiffOn (CR.of_le (by simp)) zw,
      f₁.iteratedFDerivWithin_comp_right (S i) isOpen_ball.uniqueDiffOn Wo.uniqueDiffOn zw (by simp),
      iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn ((fa i z hz).of_le (by simp)) hz.1]
    apply ContinuousMultilinearMap.opNorm_le_bound (zero_le_one.trans K1)
    intro m
    have h:‖iteratedFDeriv ℝ n (f i) (f₁ z) (fun j=>f₁ (m j))‖≤C*∏j,‖f₁ (m j)‖:=
      ((iteratedFDeriv ℝ n (f i) (f₁ z)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (B i _ hz.1 n n2) (by positivity))
    have pps(S:Finset (Fin n)):(∏j∈S,‖f₁ (m j)‖)≤∏j∈S,‖m j‖:=by
      classical
      induction S using Finset.induction_on with
      | empty=>simp
      | @insert i S h IH=>
        rw [Finset.prod_insert h,Finset.prod_insert h]
        exact mul_le_mul (Ln (m i)) IH (by positivity) (norm_nonneg _)
    have pp:(∏j:Fin n,‖f₁ (m j)‖)≤∏j:Fin n,‖m j‖:=pps Finset.univ
    exact h.trans (mul_le_mul (le_max_right _ _) pp (by positivity) (zero_le_one.trans K1))
  have gF(z:VData×VData)(n:ℕ)(n1:1≤n)(n2:n≤N):‖iteratedFDeriv ℝ n (fun z=>g₁ z) z‖≤K:=by
    cases n with
    | zero=>omega
    | succ m=>
      by_cases hm:m=0
      · subst m
        rw [norm_iteratedFDeriv_one,g₁.hasFDerivAt.fderiv]
        exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simpa only [one_mul] using Lm)).trans K1
      · have fg:fderiv ℝ (fun z=>g₁ z)=(fun _=>g₁):=funext (fun _=>g₁.hasFDerivAt.fderiv)
        change ‖iteratedFDeriv ℝ (m+1) (fun z=>g₁ z) z‖≤_
        rw [←norm_iteratedFDeriv_fderiv (n:=m),fg,iteratedFDeriv_const_of_ne hm,Pi.zero_apply,norm_zero]
        exact zero_le_one.trans K1
  refine ⟨D,D1,fun i z hz=>(L.contDiff.contDiffAt.comp z (HS i z hz)).contDiffWithinAt,?_⟩
  intro i z hz n n1 n2
  have ca:ContDiffAt ℝ ∞ (fun _ : VData×VData=>a i) z:=contDiffAt_const
  have aF:‖iteratedFDeriv ℝ n (fun _ : VData×VData=>a i) z‖≤K:=by
    rw [iteratedFDeriv_const_of_ne (Nat.ne_of_gt n1),Pi.zero_apply,norm_zero]
    exact zero_le_one.trans K1
  have pair:‖iteratedFDeriv ℝ n (H i) z‖≤K:=
    actualOuter_uniform_native_pair_jet_budget (f i∘f₁) (fun z=>(a i,g₁ z)) z n K
      ((fa i z hz).comp z f₁.contDiff.contDiffAt) (ca.prodMk g₁.contDiff.contDiffAt)
      (hF i z hz n n2)
      (actualOuter_uniform_native_pair_jet_budget (fun _=>a i) g₁ z n K ca g₁.contDiff.contDiffAt aF (gF z n n1 n2))
  change ‖iteratedFDeriv ℝ n (L∘H i) z‖≤D^n
  rw [L.iteratedFDeriv_comp_left (HS i z hz) (i:=n) (by simp)]
  apply ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg (zero_le_one.trans D1) _)
  intro m
  change ‖L (iteratedFDeriv ℝ n (H i) z m)‖≤D^n*∏j,‖m j‖
  calc
    _ ≤ ‖L‖*‖iteratedFDeriv ℝ n (H i) z m‖:=L.le_opNorm _
    _ ≤ ‖L‖*(K*∏j,‖m j‖):=mul_le_mul_of_nonneg_left
      (((iteratedFDeriv ℝ n (H i) z).le_opNorm m).trans
        (mul_le_mul_of_nonneg_right pair (by positivity))) (norm_nonneg _)
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
        ((pow_one D).symm.trans_le (pow_le_pow_right₀ D1 n1))) (by positivity)

theorem c30rTod5_the_same_actual_finite_optical_family_has_every_fixed_joint_jet_order_in_its_true_pressure_room
    {I E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (P:I→E→C30RTod5ActualAnnularPrimitive)(U:Set E)(Uo:IsOpen U)
    (R d D:ℝ)(dp:0<d)(D1:1≤D)(N:ℕ)
    (S:∀a,ContDiffOn ℝ ∞ (P a) U)
    (V:∀a x,x∈U→let z:=P a x
      ‖z‖≤R ∧ d≤(c30rTod5AnnularPrimitiveGamma z).det ∧
      d≤z.1.1 0 0 ∧ d≤z.1.2.1.1 ∧
      d≤1-actualOuterPressureDataNormSquare (c30rTod5ActualAnnularPrimitiveRead z))
    (B:∀a x,x∈U→∀n:ℕ,1≤n→n≤N→‖iteratedFDeriv ℝ n (P a) x‖≤D^n):
    let F:=fun a i=>actualOuterPressureDataRow i∘c30rTod5ActualAnnularPrimitiveRead∘P a
    ∃ C≥0,(∀a i,ContDiffOn ℝ ∞ (F a i) U) ∧ ∀a i x,x∈U→
      ∀n≤N,‖iteratedFDeriv ℝ n (F a i) x‖≤C:=by
  intro F
  let g:=c30rTod5AnnularPrimitiveGamma
  let Q:=c30rTod5ActualAnnularPrimitiveRead
  let Ω:={z | 0<(g z).det ∧ 0<z.1.1 0 0 ∧ 0<z.1.2.1.1}
  let Z:={z | 0<1-actualOuterPressureDataNormSquare z}
  let O:=Ω∩Q ⁻¹' Z
  obtain ⟨dS,Ωo,QS⟩:=c30rTod5_the_genuine_primitive_optical_annulus_has_its_smooth_measured_pressure_preprocessing
  obtain ⟨R0,Zo,RS⟩:=actualOuter_parameter_pressure_room_has_true_smooth_rows
  have Oo:IsOpen O:=QS.continuousOn.isOpen_inter_preimage Ωo Zo
  let W:=closedBall (0:C30RTod5ActualAnnularPrimitive) R∩{z | d≤(g z).det}∩
    {z | d≤z.1.1 0 0}∩{z | d≤z.1.2.1.1}
  have Ws:W⊆Ω:=fun z hz=>⟨dp.trans_le hz.1.1.2,dp.trans_le hz.1.2,dp.trans_le hz.2⟩
  have g00:Continuous (fun z:C30RTod5ActualAnnularPrimitive=>z.1.1 0 0):=
    (continuous_apply 0).comp ((continuous_apply 0).comp continuous_fst.fst)
  have ac:Continuous (fun z:C30RTod5ActualAnnularPrimitive=>z.1.2.1.1):=continuous_fst.snd.fst.fst
  have Wc:IsCompact W:=(((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const dS.continuous)).inter_right
    (isClosed_le continuous_const g00)).inter_right (isClosed_le continuous_const ac)
  let p:=fun z=>1-actualOuterPressureDataNormSquare (Q z)
  have pc:ContinuousOn p W:=continuousOn_const.sub (R0.continuous.continuousOn.comp
    (QS.continuousOn.mono Ws) (fun _ _=>mem_univ _))
  let K:=W∩{z | d≤p z}
  have Kc:IsCompact K:=by
    let _ : CompactSpace W := isCompact_iff_compactSpace.mp Wc
    let S₁:Set W:={z | d≤p z.val}
    have h:Continuous (fun z:W=>p z.val):=continuousOn_iff_continuous_domRestrict.mp pc
    have c:IsCompact S₁:=(isClosed_le continuous_const h).isCompact
    have E:K=(Subtype.val:W→C30RTod5ActualAnnularPrimitive) '' S₁:=by
      ext z
      constructor
      · intro h;exact ⟨⟨z,h.1⟩,h.2,rfl⟩
      · rintro ⟨y,h,rfl⟩;exact ⟨y.2,h⟩
    rw [E]
    exact c.image continuous_subtype_val
  have Ko:K⊆O:=fun _ z=>⟨Ws z.1,dp.trans_le z.2⟩
  have vk(a:I):MapsTo (P a) U K:=by
    intro x hx
    obtain ⟨b,m,s,t,d⟩:=V a x hx
    refine ⟨⟨⟨⟨?_,m⟩,s⟩,t⟩,d⟩
    rw [mem_closedBall,dist_zero_right]
    exact b
  let G:=fun i=>actualOuterPressureDataRow i∘Q
  have GS(i:Ix3):ContDiffOn ℝ ∞ (G i) O:=
    (RS i).comp (QS.mono inter_subset_left) (fun _ h=>h.2)
  have FS(a:I)(i:Ix3):ContDiffOn ℝ ∞ (F a i) U:=(GS i).comp (S a) ((vk a).mono_right Ko)
  choose A Ap Kjet using fun i:Ix3=>
    actualOuter_native_compact_parameter_image_pays_true_composite_jets P (G i) U O K
      Uo Oo Kc Ko (GS i) S vk D N B
  let C:=(N.factorial:ℝ)*(∑i:Ix3,A i)*D^N
  have S0:0≤∑i:Ix3,A i:=Finset.sum_nonneg (fun i _=>(Ap i).le)
  have N0:0≤(N.factorial:ℝ):=Nat.cast_nonneg _
  refine ⟨C,mul_nonneg (mul_nonneg N0 S0) (pow_nonneg (zero_le_one.trans D1) _),FS,fun a i x hx n hn=>?_⟩
  have aC:A i≤∑j:Ix3,A j:=Finset.single_le_sum (fun j _=>(Ap j).le) (Finset.mem_univ i)
  have fac:(n.factorial:ℝ)≤N.factorial:=by exact_mod_cast Nat.factorial_le hn
  exact (Kjet i a x hx n hn).trans (mul_le_mul (mul_le_mul fac aC (Ap i).le N0)
    (pow_le_pow_right₀ D1 hn) (pow_nonneg (zero_le_one.trans D1) _) (mul_nonneg N0 S0))

#print axioms c30rTod5_the_same_literal_joint_primitive_keeps_every_fixed_finite_order_of_the_original_profile_before_inserting_the_true_slope
#print axioms c30rTod5_the_same_actual_finite_optical_family_has_every_fixed_joint_jet_order_in_its_true_pressure_room
end
end EMClassification.Tod4
