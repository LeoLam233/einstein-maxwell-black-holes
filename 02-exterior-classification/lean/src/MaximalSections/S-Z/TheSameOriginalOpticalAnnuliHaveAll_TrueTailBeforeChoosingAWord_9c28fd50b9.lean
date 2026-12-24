import C30RTod5FiniteWeightedCartesianWordsPayTrueAnnularFrechetJetsAtARealAmplitudeWithoutChangingTheOriginalFieldR3
import C30RTod5TheSameWeightedOpticalFieldsSupplyAllFourPhysicalAnnularSlotJetsBeforeAnyHeightAmplitudeIsChosenR2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000

/-- Different native derivative orders may have different constants,
but the start of the actual smooth tail does not have to depend on the
word. A finite interval of original radii, not a new field, fills the
gap between the two starting radii. -/
theorem c30rTod5_the_same_raw_cartesian_word_rate_extends_back_to_one_fixed_true_smooth_tail
    (f w:SpaceModel→ℝ)(S W:ℝ)(k:ℕ)
    (W1:1≤W)(SW:S<W)
    (fs:ContDiffOn ℝ ∞ f (restActualExteriorOpen S))
    (rate:actualOuterAllCartesianWeightedRates f k w)
    (w1:∀x:SpaceModel,W<‖x‖→1≤w x)(I:List Ix3):
    ∃ C≥0,∀x:SpaceModel,W<‖x‖→
      |restTrueCartesianIterated I f x|≤C*w x/‖x‖^(I.length+k):=by
  obtain ⟨T,T1,B,B0,bound⟩:=rate I
  let O:=restActualExteriorOpen S
  have Oo:IsOpen O:=isOpen_lt continuous_const continuous_norm
  let R:=max T W
  let K:=closedBall (0:SpaceModel) R∩{x:SpaceModel|W≤‖x‖}
  have Kc:IsCompact K:=(isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have Ko:K⊆O:=fun x h=>SW.trans_le h.2
  let F:=restTrueCartesianIterated I f
  have FS:ContDiffOn ℝ ∞ F O:=by
    dsimp only [F]
    rw [actualOuter_rest_original_cartesian_words_are_same_words]
    exact actualGraph_same_smooth_height_words_regular O Oo f fs I
  have hc:ContinuousOn (fun x=>|F x|) K:=continuous_abs.comp_continuousOn (FS.continuousOn.mono Ko)
  obtain ⟨D,bD⟩:=(Kc.image_of_continuousOn hc).bddAbove
  let C:=max B (max 0 D*R^(I.length+k))
  have R0:0≤R:=(zero_le_one.trans W1).trans (le_max_right _ _)
  have C0:0≤C:=B0.trans (le_max_left _ _)
  refine ⟨C,C0,fun x hx=>?_⟩
  have rp:0<‖x‖:=zero_lt_one.trans (W1.trans_lt hx)
  have wp:0≤w x:=zero_le_one.trans (w1 x hx)
  by_cases h:T<‖x‖
  · exact (bound x h).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) wp) (pow_nonneg rp.le _))
  have q:‖x‖≤R:=(le_of_not_gt h).trans (le_max_left T W)
  have xm:x∈K:=⟨by rw [mem_closedBall,dist_zero_right];exact q,hx.le⟩
  have dm:|F x|≤max 0 D:=(bD ⟨x,xm,rfl⟩).trans (le_max_right _ _)
  apply (le_div_iff₀ (pow_pos rp _)).2
  calc
    _ ≤ max 0 D*R^(I.length+k):=mul_le_mul dm (pow_le_pow_left₀ rp.le q _) (by positivity) (le_max_left _ _)
    _ ≤ C*1:=by rw [mul_one];exact le_max_right _ _
    _ ≤ _:=mul_le_mul_of_nonneg_left (w1 x hx) C0


theorem c30rTod5_the_fixed_amplitude_annular_profiles_keep_every_finite_derivative_order_after_the_one_true_starting_radius
    (f w : SpaceModel→ℝ)(S W β:ℝ)(k N:ℕ)(b0:0≤β)(W2:2≤W)(SW:S<W)
    (FS:ContDiffOn ℝ ∞ f (restActualExteriorOpen S))
    (rates:actualOuterAllCartesianWeightedRates f k w)
    (weight:∀z:SpaceModel,W<‖z‖→1≤w z ∧ w z≤‖z‖^((k:ℝ)-β)):
    ∃ D≥0,∀x:SpaceModel,2*W<‖x‖→∀a:ℝ,|a|≤‖x‖^β→
      let u:=fun y=>a*f (actualGraphOuterDilation x (‖x‖/4) y)
      ContDiffOn ℝ ∞ u (ball (0:SpaceModel) 2) ∧
        ∀y∈ball (0:SpaceModel) 2,∀n≤N,‖iteratedFDeriv ℝ n u y‖≤D:=by
  classical
  let I:=Σ i:Fin (N+1),Fin i.val→Ix3
  let word:I→List Ix3:=fun i=>List.ofFn i.2
  have W₁:1≤W:=(by norm_num:(1:ℝ)≤2).trans W2
  choose C C0 H using (fun i:I=>c30rTod5_the_same_raw_cartesian_word_rate_extends_back_to_one_fixed_true_smooth_tail
    f w S W k W₁ SW FS rates (fun x hx=>(weight x hx).1) (word i))
  let R₂:=∑i:I,C i
  have Cn:0≤R₂:=Finset.sum_nonneg (fun i _=>C0 i)
  have Ci(i:I):C i≤R₂:=Finset.single_le_sum (fun j _=>C0 j) (Finset.mem_univ i)
  let D:=(3:ℝ)^N*(2^β*R₂)
  refine ⟨D,by dsimp only [D];positivity,?_⟩
  intro x hx a ha u
  let r:=‖x‖
  let P:=actualGraphOuterDilation x (r/4)
  let B:=ball (0:SpaceModel) 2
  have r0:0<r:=by change 2*W<r at hx;linarith only [hx,W2]
  have far(y:SpaceModel)(hy:y∈B):W<‖P y‖:=by
    have h: r/2≤‖P y‖:=(rest_actual_outer_affine_annulus_comparability x y r0 hy).1
    change 2*W<r at hx
    linarith only [h,hx]
  have into:MapsTo P B (restActualExteriorOpen S):=fun y hy=>SW.trans (far y hy)
  have PS:ContDiffOn ℝ ∞ P B:=(contDiff_const.add (contDiff_id.const_smul (r/4))).contDiffOn
  have us:ContDiffOn ℝ ∞ u B:=contDiffOn_const.mul (FS.comp PS into)
  refine ⟨us,fun y hy n hn=>?_⟩
  have bound(j:List Ix3)(hj:j.length=n):|actualGraphIteratedAxisDerivative j u y|≤2^β*R₂:=by
    let i:I:=⟨⟨j.length,Nat.lt_succ_of_le (hj.symm ▸ hn)⟩,j.get⟩
    have jE:word i=j:=List.ofFn_get j
    let q:=‖P y‖
    have q0:0<q:=(by norm_num:(0:ℝ)<2).trans_le (W2.trans (far y hy).le)
    have wb:0≤w (P y) ∧ w (P y)≤q^((k:ℝ)-β):=⟨zero_le_one.trans (weight _ (far y hy)).1,(weight _ (far y hy)).2⟩
    have hjb:|restTrueCartesianIterated j f (P y)|≤R₂*w (P y)/q^(j.length+k):=by
      have C':=H i (P y) (far y hy)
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


theorem c30rTod5_the_same_four_original_optical_fields_keep_all_orders_after_one_fixed_annular_tail_start
    (γ:SpatialCov2)(a s:SpaceModel→ℝ)(θ:SpaceModel→Ix3→ℝ)(R:ℝ)
    (g:∀i j,ContDiffOn ℝ ∞ (fun x=>γ x i j) (restActualExteriorOpen R) ∧
      actualOuterAllCartesianWeightedRates (fun x=>γ x i j) 0 actualOuterPureWeight)
    (aS:ContDiffOn ℝ ∞ a (restActualExteriorOpen R))
    (aR:actualOuterAllCartesianWeightedRates a 2 actualOuterPureWeight)
    (sS:ContDiffOn ℝ ∞ s (restActualExteriorOpen R))
    (sR:actualOuterAllCartesianWeightedRates s 0 actualOuterPureWeight)
    (t:∀i,ContDiffOn ℝ ∞ (fun x=>θ x i) (restActualExteriorOpen R) ∧
      actualOuterAllCartesianWeightedRates (fun x=>θ x i) 2 actualOuterLogWeight):
    ∃ T≥2,∀N:ℕ,∃ C≥0,∀x:SpaceModel,T<‖x‖→
      let F:=c30rTod5ReadScaledAnnularOpticalField γ a s θ x
      ContDiffOn ℝ ∞ F (ball (0:SpaceModel) 2) ∧
      ∀y∈ball (0:SpaceModel) 2,∀n≤N,‖iteratedFDeriv ℝ n F y‖≤C:=by
  classical
  obtain ⟨B,B0,_,cut⟩:=actualOuter_original_log_weight_has_sublinear_tail 2
  let W:=max 2 (max (R+1) (max 1 (B^2)))
  have W2:2≤W:=le_max_left _ _
  have RW:R<W:=(lt_add_one _).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have wt:∀z:SpaceModel,W<‖z‖→1≤actualOuterLogWeight z ∧
      actualOuterLogWeight z≤‖z‖^((2:ℝ)-(3/2:ℝ)):=by
    intro z hz
    have zo:max 1 (B^2)≤‖z‖:=((le_max_right _ _).trans (le_max_right _ _)).trans hz.le
    have z1:1≤‖z‖:=(le_max_left _ _).trans zo
    have r1:1≤1+Real.log ‖z‖:=by linarith only [Real.log_nonneg z1]
    change 1≤1+Real.log ‖z‖ ∧ 1+Real.log ‖z‖≤_
    refine ⟨r1,?_⟩
    rw [show (2:ℝ)-(3/2:ℝ)=1/2 by norm_num,←Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (cut _ zo).2
  refine ⟨2*W,by linarith only [W2],fun N=>?_⟩
  have w₀(k:ℕ):∀z:SpaceModel,W<‖z‖→1≤actualOuterPureWeight z ∧
      actualOuterPureWeight z≤‖z‖^((k:ℝ)-(k:ℝ)):=by intro z _;simp [actualOuterPureWeight]
  have each(i:C30RTod5OpticalAnnularSlots):
      ∃ C≥0,∀x:SpaceModel,2*W<‖x‖→
        let F:=fun y=>(c30rTod5ReadScaledAnnularOpticalField γ a s θ x y) i
        ContDiffOn ℝ ∞ F (ball (0:SpaceModel) 2) ∧
        ∀y∈ball (0:SpaceModel) 2,∀n≤N,‖iteratedFDeriv ℝ n F y‖≤C:=by
    cases i with
    | inl ij =>
      obtain ⟨C,c0,run⟩:=
        c30rTod5_the_fixed_amplitude_annular_profiles_keep_every_finite_derivative_order_after_the_one_true_starting_radius
          (fun x=>γ x ij.1 ij.2) actualOuterPureWeight R W 0 0 N le_rfl W2 RW (g _ _).1 (g _ _).2 (by simpa using w₀ 0)
      refine ⟨C,c0,fun x hx=>?_⟩
      have h:|(1:ℝ)|≤‖x‖^(0:ℝ):=by simp
      simpa only [one_mul,c30rTod5ReadScaledAnnularOpticalField] using run x hx 1 h
    | inr p =>
      rcases p with q|i
      · fin_cases q
        · obtain ⟨C,c0,run⟩:=
            c30rTod5_the_fixed_amplitude_annular_profiles_keep_every_finite_derivative_order_after_the_one_true_starting_radius
              a actualOuterPureWeight R W 2 2 N (by norm_num) W2 RW aS aR (w₀ 2)
          refine ⟨C,c0,fun x hx=>?_⟩
          have bb:|(‖x‖/4)^2|≤‖x‖^(2:ℝ):=by
            rw [abs_of_nonneg (sq_nonneg _),Real.rpow_two]
            exact pow_le_pow_left₀ (by positivity) (by linarith only [norm_nonneg x]) _
          simpa [c30rTod5ReadScaledAnnularOpticalField] using run x hx _ bb
        · obtain ⟨C,c0,run⟩:=
            c30rTod5_the_fixed_amplitude_annular_profiles_keep_every_finite_derivative_order_after_the_one_true_starting_radius
              s actualOuterPureWeight R W 0 0 N le_rfl W2 RW sS sR (by simpa using w₀ 0)
          refine ⟨C,c0,fun x hx=>?_⟩
          have h:|(1:ℝ)|≤‖x‖^(0:ℝ):=by simp
          have qq:(1:Fin 2)≠0:=by decide
          simpa only [one_mul,c30rTod5ReadScaledAnnularOpticalField,Fin.reduceFinMk,if_neg qq] using run x hx 1 h
      · obtain ⟨C,c0,run⟩:=
          c30rTod5_the_fixed_amplitude_annular_profiles_keep_every_finite_derivative_order_after_the_one_true_starting_radius
            (fun x=>θ x i) actualOuterLogWeight R W (3/2) 2 N (by norm_num) W2 RW (t i).1 (t i).2 wt
        refine ⟨C,c0,fun x hx=>?_⟩
        have h:|‖x‖^(3/2:ℝ)|≤‖x‖^(3/2:ℝ):=(abs_of_nonneg (by positivity)).le
        exact run x hx _ h
  choose B B0 price using each
  let C:=∑i:C30RTod5OpticalAnnularSlots,B i
  have zC:0≤C:=Finset.sum_nonneg (fun i _=>B0 i)
  have leB(i:C30RTod5OpticalAnnularSlots):B i≤C:=Finset.single_le_sum (fun j _=>B0 j) (Finset.mem_univ i)
  refine ⟨C,zC,fun x hx=>?_⟩
  have h(i:C30RTod5OpticalAnnularSlots):=price i x hx
  refine ⟨contDiffOn_pi.2 (fun i=>(h i).1),fun y hy n hn=>?_⟩
  exact actualOuter_uniform_native_finite_slot_jet_budget _ y n C zC
    (fun i=>(h i).1.contDiffAt (isOpen_ball.mem_nhds hy)) (fun i=>((h i).2 y hy n hn).trans (leB i))

#print axioms c30rTod5_the_same_raw_cartesian_word_rate_extends_back_to_one_fixed_true_smooth_tail
#print axioms c30rTod5_the_fixed_amplitude_annular_profiles_keep_every_finite_derivative_order_after_the_one_true_starting_radius
#print axioms c30rTod5_the_same_four_original_optical_fields_keep_all_orders_after_one_fixed_annular_tail_start
end
end EMClassification.Tod4
