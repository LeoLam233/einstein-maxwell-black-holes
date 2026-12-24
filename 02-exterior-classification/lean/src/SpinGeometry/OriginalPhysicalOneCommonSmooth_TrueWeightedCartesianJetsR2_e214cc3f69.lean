import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_FINITE_SLOT_SMOOTH_COEFFICIENT_PURE_WORDS_R2
import TOD4_GRAPH_ACTUAL_OUTER_SAME_HEIGHT_DILATION_WORDS_R2

/-! An ADM coefficient is evaluated on finitely many native scalar
columns of different radial weights. For the derivative at x, the
normalizing radius is held fixed: no derivatives of the radius are
substituted for derivatives of the original coefficient. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Tod4 RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

private theorem weightedWord_const_mul
    (s : ℝ) (f : SpaceModel→ℝ) (I : List Ix3) (S : ℝ)
    (sm : ContDiffOn ℝ ∞ f (restActualExteriorOpen S)) (x : SpaceModel)
    (hx : x∈restActualExteriorOpen S) :
    restTrueCartesianIterated I (fun y=>s*f y) x=s*restTrueCartesianIterated I f x := by
  have he := actualGraph_outer_same_height_axis_words_scale (0:SpaceModel) 1 s f
    (restActualExteriorOpen S) (restActualExteriorOpen S)
    (rest_actual_exterior_isOpen _) (rest_actual_exterior_isOpen _)
    (fun y hy=>by simpa only [actualGraphOuterDilation,one_smul,zero_add] using hy) sm I hx
  simpa only [actualGraphOuterDilation,one_smul,zero_add,one_pow,mul_one,
    ←actualOuter_rest_original_cartesian_words_are_same_words] using he

private theorem weightedWord_eqOn
    (f g : SpaceModel→ℝ) (I : List Ix3) (O : Set SpaceModel) (Oo : IsOpen O)
    (eq : EqOn f g O) : EqOn (restTrueCartesianIterated I f) (restTrueCartesianIterated I g) O := by
  induction I with
  | nil => exact eq
  | cons i I ih =>
    intro x hx
    change (fderiv ℝ (restTrueCartesianIterated I f) x) (endUnitAxis i)=
      (fderiv ℝ (restTrueCartesianIterated I g) x) (endUnitAxis i)
    have h : restTrueCartesianIterated I f=ᶠ[𝓝 x]restTrueCartesianIterated I g :=
      (Oo.eventually_mem hx).mono (fun y hy=>ih hy)
    exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) h.fderiv_eq

set_option maxHeartbeats 9500000 in
theorem the_same_smooth_ADM_coefficient_on_its_graded_physical_columns_has_the_true_weighted_orders_in_all_original_cartesian_words
    {I : Type*} [Fintype I] (p : SpaceModel→I→ℝ) (w : I→ℕ) (a : SpaceModel→ℝ)
    (S : ℝ) (S1 : 1≤S) (m : ℕ)
    (sm : ∀i,ContDiffOn ℝ ∞ (fun z=>p z i) (restActualExteriorOpen S))
    (rates : ∀i,actualOuterAllCartesianWeightedRates (fun z=>p z i) (w i) (fun _=>1))
    (G : (I→ℝ)→ℝ) (V K : Set (I→ℝ)) (Vo : IsOpen V) (Kc : IsCompact K) (KV : K⊆V)
    (gs : ContDiffOn ℝ ∞ G V)
    (values : ∀x∈restActualExteriorOpen S,(fun i=>‖x‖^(w i)*p x i)∈K)
    (physical : ∀x∈restActualExteriorOpen S,
      EqOn (fun z=>G (fun i=>‖x‖^(w i)*p z i)) (fun z=>‖x‖^m*a z) (restActualExteriorOpen S))
    (asm : ContDiffOn ℝ ∞ a (restActualExteriorOpen S)) :
    actualOuterAllCartesianWeightedRates a m (fun _=>1) := by
  classical
  intro word
  let n := word.length
  let O := restActualExteriorOpen S
  have Oo : IsOpen O := rest_actual_exterior_isOpen _
  let J := I×(Σ j : Fin (n+1),Fin j.val→Ix3)
  let l : J→List Ix3 := fun i=>List.ofFn i.2.2
  have all (i : J) := rates i.1 (l i)
  choose R R1 B B0 bound using all
  let A := ∑i : J,B i
  let T := S+∑i : J,R i
  let D := 1+(3:ℝ)^n*A
  have A0 : 0≤A := Finset.sum_nonneg (fun i _=>B0 i)
  have ts : S≤T := le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>zero_le_one.trans (R1 i))
  have D1 : 1≤D := le_add_of_nonneg_right (by positivity)
  obtain ⟨C,C0,chain⟩ := actualOuter_native_compact_composition_pays_pointwise_radial_powers
    (E:=SpaceModel) G V K Vo Kc KV gs n
  refine ⟨T,S1.trans ts,n.factorial*C*D^n,by positivity,fun x far=>?_⟩
  have hx : x∈O := ts.trans_lt far
  have r1 : 1≤‖x‖ := (S1.trans ts).trans far.le
  have rp : 0<‖x‖ := zero_lt_one.trans_le r1
  let P : SpaceModel→I→ℝ := fun z i=>‖x‖^(w i)*p z i
  have ps (i : I) : ContDiffOn ℝ ∞ (fun z=>P z i) O := contDiffOn_const.mul (sm i)
  have PS : ContDiffOn ℝ ∞ P O := contDiffOn_pi.mpr ps
  have pv : P x∈V := KV (values x hx)
  have pC := PS.contDiffAt (Oo.mem_nhds hx)
  obtain ⟨U,UV,Uo,xU⟩ := mem_nhds_iff.mp
    (inter_mem (Oo.mem_nhds hx) (pC.continuousAt.preimage_mem_nhds (Vo.mem_nhds pv)) :
      (O∩P ⁻¹' V)∈𝓝 x)
  have UO : U⊆O := fun y Y=>(UV Y).1
  have mapU : MapsTo P U V := fun y Y=>(UV Y).2
  have dirs (j : ℕ) (j1 : 1≤j) (jn : j≤n) :
      ‖iteratedFDeriv ℝ j P x‖≤(D/‖x‖)^j := by
    let k := (3:ℝ)^j*(A/‖x‖^j)
    have k0 : 0≤k := by dsimp only [k];positivity
    have q0 : 0≤A/‖x‖^j := by positivity
    have slot (i : I) (W : List Ix3) (Wj : W.length=j) :
        |restTrueCartesianIterated W (fun z=>P z i) x|≤A/‖x‖^j := by
      let q : J := (i,⟨⟨W.length,Nat.lt_succ_of_le (by simpa only [Wj] using jn)⟩,W.get⟩)
      have lq : l q=W := List.ofFn_get W
      have Rq : R q≤T := (Finset.single_le_sum (fun i _=>zero_le_one.trans (R1 i)) (Finset.mem_univ q)).trans
        (le_add_of_nonneg_left (zero_le_one.trans S1))
      have BA : B q≤A := Finset.single_le_sum (fun i _=>B0 i) (Finset.mem_univ q)
      have bnd := bound q x (Rq.trans_lt far)
      change |restTrueCartesianIterated (l q) (fun y=>p y i) x|≤
        B q*1/‖x‖^((l q).length+w i) at bnd
      rw [lq,Wj,mul_one,pow_add] at bnd
      change |restTrueCartesianIterated W (fun z=>‖x‖^(w i)*p z i) x|≤_
      rw [weightedWord_const_mul _ _ W S (sm i) x hx,abs_mul,abs_of_nonneg (pow_nonneg rp.le _)]
      calc
        _≤‖x‖^w i*(B q/(‖x‖^j*‖x‖^w i)) := mul_le_mul_of_nonneg_left bnd (pow_nonneg rp.le _)
        _=B q/‖x‖^j := by field_simp [rp.ne']
        _≤A/‖x‖^j := div_le_div_of_nonneg_right BA (pow_nonneg rp.le _)
    have all : ‖iteratedFDeriv ℝ j P x‖≤k := by
      apply actualOuter_uniform_native_finite_slot_jet_budget P x j k k0
        (contDiffAt_pi.mp pC)
      intro i
      exact actualOuter_native_iterated_jet_norm_from_original_cartesian_words O Oo _ (ps i)
        j x hx _ q0 (slot i)
    apply all.trans
    have Dpow : (3:ℝ)^j*A≤D^j := by
      calc
        _≤(3:ℝ)^n*A := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) jn) A0
        _≤D := le_add_of_nonneg_left zero_le_one
        _=D^1 := (pow_one D).symm
        _≤D^j := pow_le_pow_right₀ D1 j1
    rw [div_pow]
    simpa only [k,mul_div_assoc] using div_le_div_of_nonneg_right Dpow (pow_nonneg rp.le _)
  have Bnd := chain P U x (D/‖x‖) Uo xU (values x hx) mapU (PS.mono UO) dirs
  have cS : ContDiffOn ℝ ∞ (G∘P) U := gs.comp (PS.mono UO) mapU
  have evt := actualOuter_actual_cartesian_word_reads_multilinear_jet U Uo (G∘P) cS n word.get x xU
  rw [List.ofFn_get,←actualOuter_rest_original_cartesian_words_are_same_words] at evt
  have op := (iteratedFDeriv ℝ n (G∘P) x).le_opNorm (fun j=>endUnitAxis (word.get j))
  rw [evt,Real.norm_eq_abs] at op
  have unit : (∏ j : Fin n,‖endUnitAxis (word.get j)‖)=1 := by
    apply Finset.prod_eq_one
    intro i _
    rw [endUnitAxis_basis]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one _
  rw [unit,mul_one] at op
  have eq := weightedWord_eqOn (G∘P) (fun z=>‖x‖^m*a z) word O Oo (physical x hx) hx
  rw [eq,weightedWord_const_mul _ _ word S asm x hx,abs_mul,abs_of_nonneg (pow_nonneg rp.le _)] at op
  change |restTrueCartesianIterated word a x|≤(n.factorial*C*D^n)*1/‖x‖^(n+m)
  rw [mul_one,pow_add,←div_div]
  apply (le_div_iff₀ (pow_pos rp _)).mpr
  rw [mul_comm]
  exact (op.trans Bnd).trans_eq (by rw [div_pow,mul_div_assoc])

#print axioms the_same_smooth_ADM_coefficient_on_its_graded_physical_columns_has_the_true_weighted_orders_in_all_original_cartesian_words
end
end EMClassification.Tod3.C30RSeatFlux
