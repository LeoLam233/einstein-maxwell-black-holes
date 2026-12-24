import TOD4_TOD5_GRAPH_ACTUAL_REAL_ORDER_TWO_LOG_SLOT_SCALED_FRECHET_JETS_R3
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_ANNULAR_LOG_TAIL_POWER_PAYMENTS

namespace EMClassification.Tod4
open Set Filter Function Metric
open Tod3.RestHarmonic Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- A real-power amplitude is applied at the chosen original center,
not differentiated as a new field on the annulus. Each actual
Cartesian word acquires just the powers of the literal affine map. -/
theorem c30rTod5_the_fixed_real_amplitude_of_a_true_annulus_keeps_all_its_finitely_many_weighted_cartesian_derivatives
    (f w : SpaceModel→ℝ)(S Rw β:ℝ)(k N:ℕ)(b0:0≤β)
    (FS:ContDiffOn ℝ ∞ f (restActualExteriorOpen S))
    (rates:actualOuterAllCartesianWeightedRates f k w)
    (weight:∀z:SpaceModel,Rw<‖z‖→0≤w z ∧ w z≤‖z‖^((k:ℝ)-β)):
    ∃ T≥2,∃ D≥0,∀x:SpaceModel,T<‖x‖→∀a:ℝ,|a|≤‖x‖^β→
      let u:=fun y=>a*f (actualGraphOuterDilation x (‖x‖/4) y)
      ContDiffOn ℝ ∞ u (ball (0:SpaceModel) 2) ∧
        ∀y∈ball (0:SpaceModel) 2,∀n≤N,‖iteratedFDeriv ℝ n u y‖≤D:=by
  classical
  let I:=Σ i:Fin (N+1),Fin i.val→Ix3
  let word:I→List Ix3:=fun i=>List.ofFn i.2
  choose R R1 C C0 H using fun i:I=>rates (word i)
  let W:=max 2 (max S Rw)+∑i:I,R i
  let R₂:=∑i:I,C i
  have RN(i:I):0≤R i:=zero_le_one.trans (R1 i)
  have Cn:0≤R₂:=Finset.sum_nonneg (fun i _=>C0 i)
  have W₂:2≤W:=(le_max_left _ _).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>RN i)))
  have Ws:S≤W:=(le_max_left _ _).trans ((le_max_right _ _).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>RN i))))
  have Ww:Rw≤W:=(le_max_right _ _).trans ((le_max_right _ _).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>RN i))))
  have Wi(i:I):R i≤W:=(Finset.single_le_sum (fun j _=>RN j) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left (zero_le_two.trans (le_max_left _ _)))
  have Ci(i:I):C i≤R₂:=Finset.single_le_sum (fun j _=>C0 j) (Finset.mem_univ i)
  let D:=(3:ℝ)^N*(2^β*R₂)
  refine ⟨2*W,by linarith only [W₂],D,by dsimp only [D];positivity,?_⟩
  intro x hx a ha u
  let r:=‖x‖
  let P:=actualGraphOuterDilation x (r/4)
  let B:=ball (0:SpaceModel) 2
  have r0:0<r:=by change 2*W<r at hx;linarith only [hx,W₂]
  have far(y:SpaceModel)(hy:y∈B):W<‖P y‖:=by
    have h: r/2≤‖P y‖:=(rest_actual_outer_affine_annulus_comparability x y r0 hy).1
    change 2*W<r at hx
    linarith only [h,hx]
  have into:MapsTo P B (restActualExteriorOpen S):=fun y hy=>Ws.trans_lt (far y hy)
  have PS:ContDiffOn ℝ ∞ P B:=(contDiff_const.add (contDiff_id.const_smul (r/4))).contDiffOn
  have us:ContDiffOn ℝ ∞ u B:=contDiffOn_const.mul (FS.comp PS into)
  refine ⟨us,fun y hy n hn=>?_⟩
  have bound(j:List Ix3)(hj:j.length=n):|actualGraphIteratedAxisDerivative j u y|≤2^β*R₂:=by
    let i:I:=⟨⟨j.length,Nat.lt_succ_of_le (hj.symm ▸ hn)⟩,j.get⟩
    have jE:word i=j:=List.ofFn_get j
    let q:=‖P y‖
    have q0:0<q:=(by norm_num:(0:ℝ)<2).trans_le (W₂.trans (far y hy).le)
    have wb:0≤w (P y) ∧ w (P y)≤q^((k:ℝ)-β):=weight _ (Ww.trans_lt (far y hy))
    have hjb:|restTrueCartesianIterated j f (P y)|≤R₂*w (P y)/q^(j.length+k):=by
      have C':=H i (P y) ((Wi i).trans_lt (far y hy))
      rw [jE] at C'
      exact C'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Ci i) wb.1) (pow_nonneg q0.le _))
    have comp:r/2≤q:=(rest_actual_outer_affine_annulus_comparability x y r0 hy).1
    have qb:r/4≤q:=by linarith only [comp,r0]
    have sab:|a|≤2^β*q^β:=by
      rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤2) q0.le]
      exact ha.trans (Real.rpow_le_rpow r0.le (by linarith only [comp]) b0)
    have row:=actualGraph_outer_same_height_axis_words_scale x (r/4) a f
      (restActualExteriorOpen S) B (rest_actual_exterior_isOpen S) isOpen_ball into FS j hy
    change actualGraphIteratedAxisDerivative j u y=a*(r/4)^j.length*actualGraphIteratedAxisDerivative j f (P y) at row
    rw [row,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (by positivity : 0≤r/4) _),
      ←actualOuter_rest_original_cartesian_words_are_same_words]
    have upper:|a| *(r/4)^j.length≤(2^β*q^β)*q^j.length:=
      mul_le_mul sab (pow_le_pow_left₀ (by positivity) qb _) (by positivity) (by positivity)
    refine (mul_le_mul upper hjb (abs_nonneg _) (by positivity)).trans ?_
    apply (le_of_mul_le_mul_right _ (pow_pos q0 (j.length+k)))
    calc
      _=(2^β*R₂)*q^j.length*(q^β*w (P y)):=by field_simp [q0.ne'] <;> ring
      _≤(2^β*R₂)*q^j.length*(q^β*q^((k:ℝ)-β)):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left wb.2 (by positivity)) (by positivity)
      _=2^β*R₂*q^(j.length+k):=by
        rw [←Real.rpow_add q0,show β+((k:ℝ)-β)=(k:ℝ) by ring,Real.rpow_natCast,pow_add,mul_assoc]
  exact (actualOuter_native_iterated_jet_norm_from_original_cartesian_words B isOpen_ball u us n y hy
    (2^β*R₂) (by positivity) (fun j hj=>by rw [actualOuter_rest_original_cartesian_words_are_same_words];exact bound j hj)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity))

#print axioms c30rTod5_the_fixed_real_amplitude_of_a_true_annulus_keeps_all_its_finitely_many_weighted_cartesian_derivatives
end
end EMClassification.Tod4

