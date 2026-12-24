import C30RTod5TheTrueConnectedJoinBandInheritsTheSignOfItsOwnTemporalObserverR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_strict_timelike_perp_in_the_same_written_frame
    (k v : SpaceTimeModel) (T : graphMinkowskiPair k k<0)
    (B : graphMinkowskiPair k v=0) (V : graphMinkowskiPair v v=0) : v=0 := by
  have row (a b : SpaceTimeModel) :
      graphMinkowskiPair a b= -(a 0*b 0)+(a 1*b 1+a 2*b 2+a 3*b 3) := by
    unfold graphMinkowskiPair
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    have h₁ : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
    have h₂ : (Fin.succ (0 : Fin 2)).succ = (2 : Fin 4) := rfl
    have h₃ : (Fin.succ (0 : Fin 1)).succ.succ = (3 : Fin 4) := rfl
    rw [h₁,h₂,h₃]
    ring
  rw [row] at T B V
  let s := (v 1)^2+(v 2)^2+(v 3)^2
  have s₀ : 0≤s := by dsimp only [s]; positivity
  have kv : k 1*v 1+k 2*v 2+k 3*v 3=k 0*v 0 := by linarith only [B]
  have sread : (v 0)^2=s := by dsimp only [s]; nlinarith only [V]
  have eq : s=0 := by
    by_contra sn
    have sp : 0<s := lt_of_le_of_ne s₀ (Ne.symm sn)
    have ks : (k 1)^2+(k 2)^2+(k 3)^2<(k 0)^2 := by nlinarith only [T]
    have cauchy : (k 1*v 1+k 2*v 2+k 3*v 3)^2≤((k 1)^2+(k 2)^2+(k 3)^2)*s := by
      dsimp only [s]
      nlinarith only [sq_nonneg (k 1*v 2-k 2*v 1),sq_nonneg (k 1*v 3-k 3*v 1),sq_nonneg (k 2*v 3-k 3*v 2)]
    rw [kv,mul_pow,sread] at cauchy
    exact (not_lt_of_ge cauchy) (mul_lt_mul_of_pos_right ks sp)
  have v₀ : v 0=0 := by rw [eq,pow_two] at sread; exact mul_self_eq_zero.mp sread
  dsimp only [s] at eq
  have v₁ : v 1=0 := by nlinarith only [eq,sq_nonneg (v 2),sq_nonneg (v 3)]
  have v₂ : v 2=0 := by nlinarith only [eq,sq_nonneg (v 1),sq_nonneg (v 3)]
  have v₃ : v 3=0 := by nlinarith only [eq,sq_nonneg (v 1),sq_nonneg (v 2)]
  ext i
  change v i=0
  fin_cases i <;> assumption

/-- On the actual stationary graph equation the strict flux
monotonicity can be read directly from the two genuine future
unit normals. No derivative along an unrelated affine height
is needed: the difference energy is the positive determinant
density times the sum of the two true pressures' square roots
times the Lorentzian excess of the normals. It vanishes exactly
when the two actual spatial derivatives coincide. -/
theorem c30rTod5_two_true_future_graph_normals_pay_their_exact_nonnegative_physical_flux_difference_and_its_zero_case
    (G : Cov2) (z : SpaceTimeModel) (p q : GraphSlopeField)
    (S : (G z).transpose=G z) (D : (G z).det<0)
    (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (Jg : ∀ a b,chartB G z a b=graphMinkowskiPair (J a) (J b))
    (P : 0<stationaryGraphPressure G p z) (Q : 0<stationaryGraphPressure G q z) :
    let n := stationaryGraphNormalCoord G p z
    let m := stationaryGraphNormalCoord G q z
    let E := ∑ i : Ix3,(p z i-q z i)*(stationaryGraphSpatialFlux G p z i-stationaryGraphSpatialFlux G q z i)
    1≤ -chartB G z n m →
    E=chartVolumeDensity G z*
      ((Real.sqrt (stationaryGraphPressure G p z)+Real.sqrt (stationaryGraphPressure G q z))*
        (-chartB G z n m-1)) ∧
    0≤E ∧ (E=0 ↔ p z=q z) := by
  intro n m E orient
  let g := chartB G z
  let Δ := n-m
  let a := actualFillingTimeGraphConormal (p z)
  let b := actualFillingTimeGraphConormal (q z)
  let c := Real.sqrt (stationaryGraphPressure G p z)
  let d := Real.sqrt (stationaryGraphPressure G q z)
  let Ω := chartVolumeDensity G z
  have U := isUnit_iff_ne_zero.mpr D.ne
  have S' : ((G z)⁻¹).transpose=(G z)⁻¹ := by rw [Matrix.transpose_nonsing_inv,S]
  have cp : 0<c := Real.sqrt_pos.mpr P
  have dp : 0<d := Real.sqrt_pos.mpr Q
  have Ωp : 0<Ω := Real.sqrt_pos.mpr (abs_pos.mpr D.ne)
  have nu : g n n= -1 := actualGraph_written_same_physical_normal_is_unit G p z S U S' P
  have mu : g m m= -1 := actualGraph_written_same_physical_normal_is_unit G q z S U S' Q
  have sym (v w : SpaceTimeModel) : g v w=g w v :=
    c30rLead14_written_symm_of_same_matrix G z v w
      (fun i j=>congrArg (fun H : Matrix Ix4 Ix4 ℝ=>H j i) S)
  have lowerP (v : SpaceTimeModel) : ∑ i : Ix4,a i*v i= -c*g n v := by
    have h : g n v= -(∑ i : Ix4,a i*v i)/c :=
      actualGraph_written_same_physical_normal_lowering G p z S U v
    have r := (eq_div_iff cp.ne').mp h
    calc
      _ = -(g n v*c) := by rw [r]; ring
      _ = _ := by ring
  have lowerQ (v : SpaceTimeModel) : ∑ i : Ix4,b i*v i= -d*g m v := by
    have h : g m v= -(∑ i : Ix4,b i*v i)/d :=
      actualGraph_written_same_physical_normal_lowering G q z S U v
    have r := (eq_div_iff dp.ne').mp h
    calc
      _ = -(g m v*d) := by rw [r]; ring
      _ = _ := by ring
  have space :
      (∑ i : Ix3,(p z i-q z i)*(Δ i.succ))=
        (∑ i : Ix4,b i*Δ i)-(∑ i : Ix4,a i*Δ i) := by
    rw [←Finset.sum_sub_distrib]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [a,b,actualFillingTimeGraphConormal,Fin.cases_zero,Fin.cases_succ,sub_self,zero_add]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have physical :
      E=Ω*((c+d)*(-g n m-1)) := by
    have divN : g n Δ= -1-g n m := by rw [show Δ=n-m from rfl,map_sub,nu]
    have divM : g m Δ=g n m+1 := by
      rw [show Δ=n-m from rfl,map_sub,mu,sym m n,sub_neg_eq_add]
    have R : E=Ω*(∑ i : Ix3,(p z i-q z i)*Δ i.succ) := by
      change (∑ i : Ix3,(p z i-q z i)*(Ω*n i.succ-Ω*m i.succ))=_
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (p z i-q z i)*(Ω*n i.succ-Ω*m i.succ)=Ω*((p z i-q z i)*(n i.succ-m i.succ))
      ring
    rw [R,space,lowerP,lowerQ,divN,divM]
    ring
  refine ⟨physical,by rw [physical]; exact mul_nonneg Ωp.le (mul_nonneg (add_nonneg cp.le dp.le) (sub_nonneg.mpr orient)),?_⟩
  constructor
  · intro E0
    have I : -g n m-1=0 := by
      rw [physical] at E0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp E0).resolve_left Ωp.ne')).resolve_left (add_pos cp dp).ne'
    have nm : g n m= -1 := by linarith only [I]
    have tgt : g m Δ=0 := by
      rw [show Δ=n-m from rfl,map_sub,mu,sym m n,nm,sub_self]
    have d0 : g Δ Δ=0 := by
      dsimp only [Δ]
      simp only [map_sub,_root_.sub_apply,nu,mu,sym m n,nm,sub_self]
    have r : J Δ=0 := c30rTod5_strict_timelike_perp_in_the_same_written_frame (J m) (J Δ)
      (by rw [←Jg]; rw [mu]; norm_num) ((Jg m Δ).symm.trans tgt) ((Jg Δ Δ).symm.trans d0)
    have nn : n=m := sub_eq_zero.mp (J.injective (r.trans J.map_zero.symm))
    have v0 (i : Ix4) : (∑ j : Ix4,a j*(eAxis i) j)=a i := by
      rw [Finset.sum_eq_single i]
      · simp [eAxis]
      · intro j _ hj
        have h : (eAxis i) j=0 := by simp [eAxis,hj,Ne.symm hj]
        rw [h,mul_zero]
      · simp
    have v1 (i : Ix4) : (∑ j : Ix4,b j*(eAxis i) j)=b i := by
      rw [Finset.sum_eq_single i]
      · simp [eAxis]
      · intro j _ hj
        have h : (eAxis i) j=0 := by simp [eAxis,hj,Ne.symm hj]
        rw [h,mul_zero]
      · simp
    have g0 : g m (eAxis 0)≠0 := by
      intro g0
      have h := lowerQ (eAxis 0)
      rw [v1,g0,mul_zero] at h
      have b0 : b 0=1 := rfl
      linarith only [b0,h]
    have cd : c=d := by
      have h := lowerP (eAxis 0)
      have k := lowerQ (eAxis 0)
      rw [v0,nn,show a 0=1 from rfl] at h
      rw [v1,show b 0=1 from rfl] at k
      apply mul_right_cancel₀ g0
      linarith only [h,k]
    funext i
    have h := lowerP (eAxis i.succ)
    have k := lowerQ (eAxis i.succ)
    rw [v0,nn,cd,show a i.succ= -p z i from rfl] at h
    rw [v1,show b i.succ= -q z i from rfl] at k
    linarith only [h,k]
  · intro pq
    unfold E stationaryGraphSpatialFlux stationaryGraphNormalCoord stationaryGraphPressure
    simp only [pq,sub_self,zero_mul,Finset.sum_const_zero]


/-- The actual timelike stationary orbit supplies the common
orientation, because both genuine graph conormals take the value
one on the very same Killing column. -/
theorem c30rTod5_one_actual_timelike_stationary_column_orients_both_real_graph_normals
    (G : Cov2) (z : SpaceTimeModel) (p q : GraphSlopeField)
    (S : (G z).transpose=G z) (D : IsUnit (G z).det)
    (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (Jg : ∀ a b,chartB G z a b=graphMinkowskiPair (J a) (J b))
    (P : 0<stationaryGraphPressure G p z) (Q : 0<stationaryGraphPressure G q z)
    (T : chartB G z (eAxis 0) (eAxis 0)<0) :
    1≤ -chartB G z (stationaryGraphNormalCoord G p z) (stationaryGraphNormalCoord G q z) := by
  let a := Real.sqrt (-chartB G z (eAxis 0) (eAxis 0))
  let W := a⁻¹ • eAxis 0
  have ap : 0<a := Real.sqrt_pos.mpr (neg_pos.mpr T)
  have asq : a^2= -chartB G z (eAxis 0) (eAxis 0) :=
    Real.sq_sqrt (neg_nonneg.mpr T.le)
  have Wu : chartB G z W W= -1 := by
    dsimp only [W]
    have read : chartB G z (eAxis 0) (eAxis 0)= -(a^2) := by linarith only [asq]
    rw [(chartB G z (a⁻¹ • eAxis 0)).map_smul]
    change a⁻¹*chartB G z (a⁻¹ • eAxis 0) (eAxis 0) = -1
    rw [(chartB G z).map_smul]
    change a⁻¹*(a⁻¹*chartB G z (eAxis 0) (eAxis 0)) = -1
    rw [read]
    field_simp [ap.ne'] <;> ring
  have pos (r : GraphSlopeField) (R : 0<stationaryGraphPressure G r z) :
      0< -chartB G z (stationaryGraphNormalCoord G r z) W := by
    have eq := actualGraph_written_same_physical_normal_lowering G r z S D (eAxis 0)
    have ta : (∑ j : Ix4,actualFillingTimeGraphConormal (r z) j*(eAxis 0) j)=1 := by
      rw [Finset.sum_eq_single 0]
      · simp [eAxis,actualFillingTimeGraphConormal]
      · intro j _ hj
        have zero : (eAxis 0) j=0 := by simp [eAxis,hj,Ne.symm hj]
        rw [zero,mul_zero]
      · simp
    change chartB G z (stationaryGraphNormalCoord G r z) (eAxis 0)=
      -(∑ j : Ix4,actualFillingTimeGraphConormal (r z) j*(eAxis 0) j)/
        Real.sqrt (stationaryGraphPressure G r z) at eq
    rw [ta] at eq
    change 0< -chartB G z (stationaryGraphNormalCoord G r z) (a⁻¹ • eAxis 0)
    rw [map_smul,smul_eq_mul,eq]
    have Q₀ := Real.sqrt_pos.mpr R
    have eq' : -(a⁻¹*(-1/Real.sqrt (stationaryGraphPressure G r z)))=
        a⁻¹*(1/Real.sqrt (stationaryGraphPressure G r z)) := by ring
    rw [eq']
    exact mul_pos (inv_pos.mpr ap) (one_div_pos.mpr Q₀)
  have Sy : ((G z)⁻¹).transpose=(G z)⁻¹ := by rw [Matrix.transpose_nonsing_inv,S]
  exact (c30rTod5_the_same_original_unit_graph_normal_transfers_its_native_rim_angle_to_the_fixed_future_observer
    G z (stationaryGraphNormalCoord G p z) W (stationaryGraphNormalCoord G q z) S J Jg
    (actualGraph_written_same_physical_normal_is_unit G p z S D Sy P) Wu
    (actualGraph_written_same_physical_normal_is_unit G q z S D Sy Q)
    (pos p P) (pos q Q)).1

#print axioms c30rTod5_two_true_future_graph_normals_pay_their_exact_nonnegative_physical_flux_difference_and_its_zero_case
#print axioms c30rTod5_one_actual_timelike_stationary_column_orients_both_real_graph_normals
end
end EMClassification.Tod4
