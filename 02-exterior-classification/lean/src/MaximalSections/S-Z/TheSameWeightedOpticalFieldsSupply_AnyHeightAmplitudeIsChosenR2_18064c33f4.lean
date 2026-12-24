import C30RTod5FiniteWeightedCartesianWordsPayTrueAnnularFrechetJetsAtARealAmplitudeWithoutChangingTheOriginalFieldR3
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_PARAMETER_FINITE_SLOT_ITERATED_JETS_R2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

abbrev C30RTod5OpticalAnnularSlots := (Ix3×Ix3) ⊕ (Fin 2 ⊕ Ix3)

def c30rTod5ReadScaledAnnularOpticalField
    (γ:SpatialCov2)(a s:SpaceModel→ℝ)(θ:SpaceModel→Ix3→ℝ)
    (x y:SpaceModel):(C30RTod5OpticalAnnularSlots→ℝ):=
  let r:=‖x‖
  let ρ:=r/4
  let z:=actualGraphOuterDilation x ρ y
  fun i=>match i with
  | .inl ij=>γ z ij.1 ij.2
  | .inr (.inl b)=>if b=0 then ρ^2*a z else s z
  | .inr (.inr i)=>r^(3/2:ℝ)*θ z i

private theorem c30rTod5_true_log_weight_eventually_fits_the_square_root_radius :
    ∃ R≥1,∀z:SpaceModel,R<‖z‖→0≤actualOuterLogWeight z ∧
      actualOuterLogWeight z≤‖z‖^(1/2:ℝ):=by
  obtain ⟨B,B0,h,_⟩:=actualOuter_original_log_weight_has_sublinear_tail 1
  let u:=max 1 B
  have u1:1≤u:=le_max_left _ _
  have up:0≤u:=zero_le_one.trans u1
  refine ⟨u^3,one_le_pow₀ u1,fun z hz=>?_⟩
  have z1:1≤‖z‖:=(one_le_pow₀ u1).trans hz.le
  have z0:0<‖z‖:=zero_lt_one.trans_le z1
  have Pu:(u^3)^(1/3:ℝ)=u:=by
    rw [←Real.rpow_natCast,←Real.rpow_mul up]
    norm_num
  have uz:u≤‖z‖^(1/3:ℝ):=Pu.symm.le.trans (Real.rpow_le_rpow (pow_nonneg up _) hz.le (by norm_num))
  refine ⟨add_nonneg zero_le_one (Real.log_nonneg z1),?_⟩
  change 1+Real.log ‖z‖≤_
  calc
    _ ≤ B*‖z‖^(1/6:ℝ):=by simpa only [pow_one] using h ‖z‖ z1
    _ ≤ ‖z‖^(1/3:ℝ)*‖z‖^(1/6:ℝ):=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans uz) (Real.rpow_nonneg z0.le _)
    _ = _ := by rw [←Real.rpow_add z0,show (1/3:ℝ)+1/6=1/2 by ring]

theorem c30rTod5_the_actual_four_original_weighted_fields_give_one_physical_annular_profile_with_all_joint_jets
    (γ:SpatialCov2)(a s:SpaceModel→ℝ)(θ:SpaceModel→Ix3→ℝ)(R:ℝ)(N:ℕ)
    (g:∀i j,ContDiffOn ℝ ∞ (fun x=>γ x i j) (restActualExteriorOpen R) ∧
      actualOuterAllCartesianWeightedRates (fun x=>γ x i j) 0 actualOuterPureWeight)
    (aS:ContDiffOn ℝ ∞ a (restActualExteriorOpen R))
    (aR:actualOuterAllCartesianWeightedRates a 2 actualOuterPureWeight)
    (sS:ContDiffOn ℝ ∞ s (restActualExteriorOpen R))
    (sR:actualOuterAllCartesianWeightedRates s 0 actualOuterPureWeight)
    (t:∀i,ContDiffOn ℝ ∞ (fun x=>θ x i) (restActualExteriorOpen R) ∧
      actualOuterAllCartesianWeightedRates (fun x=>θ x i) 2 actualOuterLogWeight):
    ∃ T≥2,∃ C≥0,∀x:SpaceModel,T<‖x‖→
      let F:=c30rTod5ReadScaledAnnularOpticalField γ a s θ x
      ContDiffOn ℝ ∞ F (ball (0:SpaceModel) 2) ∧
      ∀y∈ball (0:SpaceModel) 2,∀n≤N,‖iteratedFDeriv ℝ n F y‖≤C:=by
  classical
  obtain ⟨Rw,Rw1,rW⟩:=c30rTod5_true_log_weight_eventually_fits_the_square_root_radius
  have w₀(k:ℕ):∀ z:SpaceModel,1<‖z‖→0≤actualOuterPureWeight z ∧
      actualOuterPureWeight z≤‖z‖^((k:ℝ)-(k:ℝ)):=by intro z _;simp [actualOuterPureWeight]
  have lw:∀z:SpaceModel,Rw<‖z‖→0≤actualOuterLogWeight z ∧
      actualOuterLogWeight z≤‖z‖^((2:ℝ)-(3/2:ℝ)):=by
    intro z hz
    have e:((2:ℝ)-(3/2:ℝ))=(1/2:ℝ):=by norm_num
    rw [e]
    exact rW z hz
  have each(i:C30RTod5OpticalAnnularSlots):
      ∃ T≥2,∃ C≥0,∀x:SpaceModel,T<‖x‖→
        let F:=fun y=>(c30rTod5ReadScaledAnnularOpticalField γ a s θ x y) i
        ContDiffOn ℝ ∞ F (ball (0:SpaceModel) 2) ∧
        ∀y∈ball (0:SpaceModel) 2,∀n≤N,‖iteratedFDeriv ℝ n F y‖≤C:=by
    cases i with
    | inl ij =>
      obtain ⟨T,t2,C,c0,run⟩:=
        c30rTod5_the_fixed_real_amplitude_of_a_true_annulus_keeps_all_its_finitely_many_weighted_cartesian_derivatives
          (fun x=>γ x ij.1 ij.2) actualOuterPureWeight R 1 0 0 N le_rfl (g _ _).1 (g _ _).2 (by simpa using w₀ 0)
      refine ⟨T,t2,C,c0,fun x hx=>?_⟩
      have h:|(1:ℝ)|≤‖x‖^(0:ℝ):=by simp
      simpa only [one_mul,c30rTod5ReadScaledAnnularOpticalField] using run x hx 1 h
    | inr p =>
      rcases p with q|i
      · fin_cases q
        · obtain ⟨T,t2,C,c0,run⟩:=
            c30rTod5_the_fixed_real_amplitude_of_a_true_annulus_keeps_all_its_finitely_many_weighted_cartesian_derivatives
              a actualOuterPureWeight R 1 2 2 N (by norm_num) aS aR (w₀ 2)
          refine ⟨T,t2,C,c0,fun x hx=>?_⟩
          have bb:|(‖x‖/4)^2|≤‖x‖^(2:ℝ):=by
            rw [abs_of_nonneg (sq_nonneg _),Real.rpow_two]
            exact pow_le_pow_left₀ (by positivity) (by linarith only [norm_nonneg x]) _
          simpa [c30rTod5ReadScaledAnnularOpticalField] using run x hx _ bb
        · obtain ⟨T,t2,C,c0,run⟩:=
            c30rTod5_the_fixed_real_amplitude_of_a_true_annulus_keeps_all_its_finitely_many_weighted_cartesian_derivatives
              s actualOuterPureWeight R 1 0 0 N le_rfl sS sR (by simpa using w₀ 0)
          refine ⟨T,t2,C,c0,fun x hx=>?_⟩
          have h:|(1:ℝ)|≤‖x‖^(0:ℝ):=by simp
          have qq:(1:Fin 2)≠0:=by decide
          simpa only [one_mul,c30rTod5ReadScaledAnnularOpticalField,Fin.reduceFinMk,if_neg qq] using run x hx 1 h
      · obtain ⟨T,t2,C,c0,run⟩:=
          c30rTod5_the_fixed_real_amplitude_of_a_true_annulus_keeps_all_its_finitely_many_weighted_cartesian_derivatives
            (fun x=>θ x i) actualOuterLogWeight R Rw (3/2) 2 N (by norm_num) (t i).1 (t i).2 lw
        refine ⟨T,t2,C,c0,fun x hx=>?_⟩
        have h:|‖x‖^(3/2:ℝ)|≤‖x‖^(3/2:ℝ):=(abs_of_nonneg (by positivity)).le
        exact run x hx _ h
  choose A A2 B B0 price using each
  let T:=2+∑i:C30RTod5OpticalAnnularSlots,A i
  let C:=∑i:C30RTod5OpticalAnnularSlots,B i
  have zA(i:C30RTod5OpticalAnnularSlots):0≤A i:=(by norm_num:(0:ℝ)≤2).trans (A2 i)
  have zC:0≤C:=Finset.sum_nonneg (fun i _=>B0 i)
  have t2:2≤T:=le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>zA i))
  have leA(i:C30RTod5OpticalAnnularSlots):A i≤T:=
    (Finset.single_le_sum (fun j _=>zA j) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (by norm_num))
  have leB(i:C30RTod5OpticalAnnularSlots):B i≤C:=Finset.single_le_sum (fun j _=>B0 j) (Finset.mem_univ i)
  refine ⟨T,t2,C,zC,fun x hx=>?_⟩
  have h(i:C30RTod5OpticalAnnularSlots):=price i x ((leA i).trans_lt hx)
  refine ⟨contDiffOn_pi.2 (fun i=>(h i).1),fun y hy n hn=>?_⟩
  exact actualOuter_uniform_native_finite_slot_jet_budget _ y n C zC
    (fun i=>(h i).1.contDiffAt (isOpen_ball.mem_nhds hy)) (fun i=>((h i).2 y hy n hn).trans (leB i))

#print axioms c30rTod5_the_actual_four_original_weighted_fields_give_one_physical_annular_profile_with_all_joint_jets
end
end EMClassification.Tod4

