import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_SYMBOL_IS_TRUE_FULL_JET_COERCIVITY_R2
import TOD4_GRAPH_ACTUAL_OUTER_NONCIRCULAR_TRUE_DRIFT_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

private theorem c30rTod5_annularPressure_pair_symm
    (A:Matrix Ix3 Ix3 ℝ)(s:∀i j,A i j=A j i)(u v:Ix3→ℝ):
    u ⬝ᵥ (A *ᵥ v)=v ⬝ᵥ (A *ᵥ u):=by
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [s i j]
  ring

theorem c30rTod5_the_native_annular_slope_row_has_its_actual_inverse_and_symmetric_rank_one_derivative
    (γ:Matrix Ix3 Ix3 ℝ)(l s:ℝ)(θ p e:Ix3→ℝ)(i:Ix3)
    (sym:∀i j,γ⁻¹ i j=γ⁻¹ j i)
    (pos:0<1-actualOuterNativePressureNormSquare γ l s θ p):
    let J:=γ⁻¹
    let m:=Real.sqrt γ.det*s
    let k:=l^2*s^2
    let P:=1-actualOuterNativePressureNormSquare γ l s θ p
    let a:=J *ᵥ (p+θ)
    HasDerivAt (fun t:ℝ=>actualOuterNativePressureRow γ l s θ (p+t • e) i)
      (m/Real.sqrt P*((J *ᵥ e) i+k*(e ⬝ᵥ a)*a i/P)) 0:=by
  intro J m k P a
  let u:=p+θ
  let q:=e ⬝ᵥ a
  let n:=e ⬝ᵥ (J *ᵥ e)
  let b:ℝ→ℝ:=fun t=>P-2*(k*q)*t-(k*n)*t^2
  have split(t:ℝ):(p+t • e)+θ=u+t • e:=by dsimp only [u];abel
  have den(t:ℝ):1-actualOuterNativePressureNormSquare γ l s θ (p+t • e)=b t:=by
    unfold actualOuterNativePressureNormSquare
    rw [split,Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,smul_dotProduct,
      dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul]
    simp only [smul_eq_mul]
    rw [c30rTod5_annularPressure_pair_symm J sym u e]
    change 1-k*((u ⬝ᵥ (J *ᵥ u))+t*q+t*(q+t*n))=
      1-k*(u ⬝ᵥ (J *ᵥ u))-2*(k*q)*t-(k*n)*t^2
    ring
  have eq:(fun t:ℝ=>actualOuterNativePressureRow γ l s θ (p+t • e) i)=
      fun t=>m*(a i+t*(J *ᵥ e) i)/Real.sqrt (b t):=by
    funext t
    unfold actualOuterNativePressureRow
    rw [den,split,Matrix.mulVec_add,Matrix.mulVec_smul]
    change Real.sqrt γ.det*(s/Real.sqrt (b t))*(a i+t*(J *ᵥ e) i)=_
    unfold m
    ring
  have ht:HasDerivAt (fun t:ℝ=>t) 1 0:=hasDerivAt_id 0
  have h₂:HasDerivAt (fun t:ℝ=>t^2) 0 0:=by
    change HasDerivAt ((fun t:ℝ=>t)^2) (0:ℝ) 0
    simpa using ht.pow 2
  have bd:HasDerivAt b (-(2*(k*q))) 0:=by
    change HasDerivAt ((fun t:ℝ=>P-2*(k*q)*t)-(fun t:ℝ=>(k*n)*t^2)) (-(2*(k*q))) 0
    simpa only [one_mul,mul_one,mul_zero,zero_sub,sub_zero] using
      (((ht.const_mul (2*(k*q))).const_sub P).sub (h₂.const_mul (k*n)))
  have b0:b 0=P:=by simp [b]
  have bs:HasDerivAt (fun t=>Real.sqrt (b t)) (-(2*(k*q))/(2*Real.sqrt P)) 0:=by
    rw [←b0]
    exact bd.sqrt (b0.symm ▸ pos.ne')
  have bz:Real.sqrt (b 0)≠0:=Real.sqrt_ne_zero'.mpr (b0.symm ▸ pos)
  have top:HasDerivAt (fun t:ℝ=>m*(a i+t*(J *ᵥ e) i)) (m*(J *ᵥ e) i) 0:=by
    simpa only [one_mul] using ((ht.mul_const ((J *ᵥ e) i)).const_add (a i)).const_mul m
  rw [eq]
  refine (top.div bs bz).congr_deriv ?_
  have ps:Real.sqrt P≠0:=Real.sqrt_ne_zero'.mpr pos
  have ps2:(Real.sqrt P)^2=P:=Real.sq_sqrt pos.le
  simp only [b0,zero_mul,add_zero]
  dsimp only [q]
  have pn:P≠0:=pos.ne'
  field_simp [ps,pn] <;> simp only [ps2] <;> field_simp [pn] <;> ring

/-- Each coefficient of the true principal matrix is read in its own
independent actual trial slope. The conformal volume factor is retained,
and positivity or symmetry is not assumed for a different operator. -/
theorem c30rTod5_the_exact_outer_pressure_rows_have_their_true_symmetric_uniformly_elliptic_slope_matrix
    (F:Ix3→SpaceModel×SpaceModel→ℝ)(z:SpaceModel×SpaceModel)
    (γ:Matrix Ix3 Ix3 ℝ)(l s m ell:ℝ)(θ:Ix3→ℝ)
    (D:∀i,DifferentiableAt ℝ (F i) z)
    (row:∀i q,F i (z.1,q)=actualOuterNativePressureRow γ l s θ (fun j=>q j) i)
    (lp:0<l)(sp:0<s)(mp:0<m)(ep:0<ell)
    (floor:m≤Real.sqrt γ.det*s)(sym:∀i j,γ⁻¹ i j=γ⁻¹ j i)
    (pos:0<1-actualOuterNativePressureNormSquare γ l s θ (fun j=>z.2 j) ∧
      1-actualOuterNativePressureNormSquare γ l s θ (fun j=>z.2 j)≤1)
    (el:∀v:SpaceModel,ell*‖v‖^2≤(fun i=>v i) ⬝ᵥ (γ⁻¹ *ᵥ (fun i=>v i))):
    (∀i j,fderiv ℝ (F i) z (0,endUnitAxis j)=fderiv ℝ (F j) z (0,endUnitAxis i)) ∧
    ∀v:SpaceModel,(m*ell)*‖v‖^2≤
      ∑i:Ix3,(∑j:Ix3,fderiv ℝ (F i) z (0,endUnitAxis j)*v j)*v i:=by
  let p:=fun j=>z.2 j
  let J:=γ⁻¹
  let w:=J *ᵥ (p+θ)
  let P:=1-actualOuterNativePressureNormSquare γ l s θ p
  let k:=l^2*s^2
  have slot(i j:Ix3):
      fderiv ℝ (F i) z (0,endUnitAxis j)=
        Real.sqrt γ.det*s/Real.sqrt P*(J i j+k*w i*w j/P):=by
    let e:=fun q:Ix3=>endUnitAxis j q
    let c:=fun t:ℝ=>z+t • ((0,endUnitAxis j):SpaceModel×SpaceModel)
    have cd:HasDerivAt c (0,endUnitAxis j) 0:=by
      simpa only [one_smul,id_eq,c] using ((hasDerivAt_id (0:ℝ)).smul_const ((0,endUnitAxis j):SpaceModel×SpaceModel)).const_add z
    have c0:c 0=z:=by simp [c]
    have d:HasDerivAt (F i∘c) (fderiv ℝ (F i) z (0,endUnitAxis j)) 0:=
      (D i).hasFDerivAt.comp_hasDerivAt_of_eq 0 cd c0.symm
    have cR:(F i∘c)=(fun t:ℝ=>actualOuterNativePressureRow γ l s θ (p+t • e) i):=by
      funext t
      change F i (z.1+t • (0:SpaceModel),z.2+t • endUnitAxis j)=_
      simp only [smul_zero,add_zero]
      rw [row]
      rfl
    rw [cR] at d
    have basis(q:Ix3):e q=(if q=j then 1 else 0):=by
      change (if j=q then (1:ℝ) else 0)=(if q=j then 1 else 0)
      by_cases h:q=j
      · subst q
        simp
      · simp [h,Ne.symm h]
    have V:(J *ᵥ e) i=J i j:=by
      change ∑q:Ix3,J i q*e q=J i j
      simp only [basis,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have ev:e ⬝ᵥ w=w j:=by
      simp only [dotProduct,basis,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have r:=d.unique (c30rTod5_the_native_annular_slope_row_has_its_actual_inverse_and_symmetric_rank_one_derivative
      γ l s θ p e i sym pos.1)
    change fderiv ℝ (F i) z (0,endUnitAxis j)=
      Real.sqrt γ.det*s/Real.sqrt P*((J *ᵥ e) i+k*(e ⬝ᵥ w)*w i/P) at r
    rw [V,ev] at r
    exact r.trans (by ring)
  refine ⟨fun i j=>?_ ,?_⟩
  · rw [slot,slot,show J i j=J j i from sym i j]
    ring
  · let b:ActualGraphFullJet:=(z.1,0,z.2)
    let T:=actualGraphStationaryJetProject
    have bx:T b=z:=Prod.ext rfl rfl
    have d(i:Ix3):HasFDerivAt (F i∘T) ((fderiv ℝ (F i) z).comp T) b:=by
      have d₀:HasFDerivAt (F i) (fderiv ℝ (F i) z) (T b):=bx.symm ▸ (D i).hasFDerivAt
      exact d₀.comp b T.hasFDerivAt
    have Q:=actualOuter_same_native_pressure_symbol_pays_full_jet_coercivity
      (fun i=>F i∘T) b γ l s m ell θ
      (fun i=>(d i).differentiableAt) (fun i q=>row i q) lp sp mp ep floor sym pos el
    intro v
    have tp(j:Ix3):T (0,0,endUnitAxis j)=(0,endUnitAxis j):=rfl
    simpa only [(d _).fderiv,ContinuousLinearMap.comp_apply,tp] using Q v

#print axioms c30rTod5_the_native_annular_slope_row_has_its_actual_inverse_and_symmetric_rank_one_derivative
#print axioms c30rTod5_the_exact_outer_pressure_rows_have_their_true_symmetric_uniformly_elliptic_slope_matrix
end
end EMClassification.Tod4

