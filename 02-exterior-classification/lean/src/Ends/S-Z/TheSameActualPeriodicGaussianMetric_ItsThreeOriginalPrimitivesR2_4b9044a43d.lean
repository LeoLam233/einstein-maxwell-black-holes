import TOD2_CORNER_GNC_ACTUAL_CUT_STAR_TIME_ORDER_R3
import TOD2_CORNER_GNC_ACTUAL_FLAT_PERIODIC_MINUS_SAME_TIME_ZERO_R3
import TOD2_CORNER_GNC_ACTUAL_PERIODIC_RADIAL_PRICES_ALL_TIMES_R2
import TOD2_CORNER_GNC_ACTUAL_TIME_FLAT_PHYSICAL_STRESS
import TOD2_CORNER_GNC_ACTUAL_TIME_ORDER_RING_R2
import TOD4_FIXED_CHART_STATIONARY_HODGE_R2
import TOD4_KOMAR_ACTUAL_TWO_R2
/-! The original positive-side and periodic jet lemmas are kept together here for the same material field calculation in §5.5. -/
namespace EMClassification.C30RSeatEnds.OriginalPotentialJets
open Set Filter Function Tod4 WedgeEdge Tod3.StationaryPrimitive Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
theorem actual_native_original_time_flat_finite_product
    {I : Type*} (S : Finset I) (f : I→SpaceTimeModel→ℝ)
    (O : Set SpaceTimeModel) (o : IsOpen O) (n : ℕ)
    (F : ∀ i,gncActualTimeFlatOrder O n (f i)) :
    gncActualTimeFlatOrder O n (fun x=>∏ i∈S,f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using gnc_actual_time_flat_const O n 1
  | insert i S hi IH =>
    simp only [Finset.prod_insert hi]
    exact gnc_actual_time_flat_mul _ _ O o n (F i) IH

theorem actual_native_original_time_flat_determinant
    (G : Cov2) (O : Set SpaceTimeModel) (o : IsOpen O) (n : ℕ)
    (P : ∀ a b,gncActualTimeFlatOrder O n (fun y=>G y a b)) :
    gncActualTimeFlatOrder O n (fun y=>(G y).det) := by
  classical
  simp only [Matrix.det_apply']
  refine gnc_actual_time_flat_finite_sum Finset.univ _ O o n (fun σ _=>?_ )
  exact gnc_actual_time_flat_mul _ _ O o n (gnc_actual_time_flat_const O n _)
    (actual_native_original_time_flat_finite_product Finset.univ (fun i y=>G y (σ i) i) O o n
      (fun i=>P (σ i) i))

theorem actual_native_original_time_flat_same_ambient_Hodge
    (G F : Cov2) (s : ℝ) (O : Set SpaceTimeModel) (o : IsOpen O) (n : ℕ)
    (G₀ : ∀ a b,gncActualTimeFlatOrder O n (fun y=>G y a b))
    (F₀ : ∀ a b,gncActualTimeFlatOrder O n (fun y=>F y a b))
    (lor : ∀ x∈O,(G x).det<0) (i j : Ix4) :
    gncActualTimeFlatOrder O n (fun y=>writtenFixedHodge G F s y i j) := by
  have det : gncActualTimeFlatOrder O n (fun y=> -(G y).det) := by
    simpa only [zero_sub] using gnc_actual_time_flat_sub _ _ O o n
      (gnc_actual_time_flat_const O n 0) (actual_native_original_time_flat_determinant G O o n G₀)
  have volume := gnc_actual_time_flat_sqrt _ O o n det (fun x hx=>neg_pos.mpr (lor x hx))
  have q := gnc_actual_time_flat_same_inverse_metric G O o n G₀ lor
  have r := gnc_actual_time_flat_same_raised_Maxwell G F O o n q F₀
  have h (a b : Ix4) : gncActualTimeFlatOrder O n
      (fun y=>leviCivita i j a b*raiseTwo G F y a b) :=
    gnc_actual_time_flat_mul _ _ O o n (gnc_actual_time_flat_const O n _) (r a b)
  have h' := gnc_actual_time_flat_finite_sum Finset.univ _ O o n
    (fun a _=>gnc_actual_time_flat_finite_sum Finset.univ _ O o n (fun b _=>h a b))
  unfold writtenFixedHodge hodgeTwo
  simp only [div_eq_mul_inv]
  exact gnc_actual_time_flat_mul _ _ O o n (gnc_actual_time_flat_const O n s)
    (gnc_actual_time_flat_mul _ _ O o n
      (gnc_actual_time_flat_mul _ _ O o n volume (gnc_actual_time_flat_const O n (2:ℝ)⁻¹)) h')

theorem actual_native_original_time_flat_same_contraction_with_the_stationary_generator
    (T : SpaceTimeModel→SpaceTimeModel) (F : Cov2)
    (O : Set SpaceTimeModel) (o : IsOpen O) (n : ℕ)
    (T₀ : ∀ i,gncActualTimeFlatOrder O n (fun y=>T y i))
    (F₀ : ∀ i j,gncActualTimeFlatOrder O n (fun y=>F y i j)) (i : Ix4) :
    gncActualTimeFlatOrder O n (fun y=>contractTwo (fun x a=>T x a) F y i) := by
  unfold contractTwo
  exact gnc_actual_time_flat_finite_sum Finset.univ _ O o n
    (fun a _=>gnc_actual_time_flat_mul _ _ O o n (T₀ a) (F₀ a i))


theorem actual_native_time_partial_preserves_the_same_open_side_scalar_equality
    (O U : Set SpaceTimeModel) (o : IsOpen O) (u : IsOpen U)
    (f g : SpaceTimeModel→ℝ) (same : EqOn f g (U∩O)) (j : Ix4) :
    EqOn (fun z=>chartPartial f z j) (fun z=>chartPartial g z j) (U∩O) := by
  intro x hx
  have H : f=ᶠ[𝓝 x]g := ((u.inter o).eventually_mem hx).mono (fun _ y=>same y)
  change fderiv ℝ f x (eAxis j)=fderiv ℝ g x (eAxis j)
  exact DFunLike.congr_fun (H.fderiv_eq (𝕜:=ℝ)) (eAxis j)

theorem actual_native_all_same_radial_words_remain_equal_on_the_actual_open_side
    (O U : Set SpaceTimeModel) (o : IsOpen O) (u : IsOpen U)
    (f g : SpaceTimeModel→ℝ) (same : EqOn f g (U∩O)) (n : ℕ) :
    EqOn (gncActualRealRadialWord n f) (gncActualRealRadialWord n g) (U∩O) := by
  induction n with
  | zero => exact same
  | succ n ih =>
    exact actual_native_time_partial_preserves_the_same_open_side_scalar_equality O U o u _ _ ih 1

theorem actual_native_all_time_flat_jet_rows_transfer_to_the_same_original_sheet_from_its_open_side_alone
    (O U : Set SpaceTimeModel) (o : IsOpen O) (u : IsOpen U)
    (near : ∀ x∈O, axisRead 1 x=0→x∈closure U)
    (f g : SpaceTimeModel→ℝ) (F : ContDiffOn ℝ ∞ f O)
    (same : EqOn f g (U∩O)) (n : ℕ) (G : gncActualTimeFlatOrder O n g) :
    gncActualTimeFlatOrder O n f := by
  refine ⟨F,fun x hx hr k hk=>?_⟩
  let l := 𝓝[U] x
  let _ : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (near x hx hr)
  let L := gncActualRealRadialWord k (gncActualTimePartial f)
  let R := gncActualRealRadialWord k (gncActualTimePartial g)
  have Ls : ContDiffOn ℝ ∞ L O := gnc_actual_radial_word_smoothOn _ O o
    (gnc_actual_smooth_partial_on_open _ O o F 0) k
  have Rs : ContDiffOn ℝ ∞ R O := gnc_actual_radial_word_smoothOn _ O o
    (gnc_actual_smooth_partial_on_open _ O o G.1 0) k
  have read : EqOn L R (U∩O) :=
    actual_native_all_same_radial_words_remain_equal_on_the_actual_open_side O U o u _ _
      (actual_native_time_partial_preserves_the_same_open_side_scalar_equality O U o u f g same 0) k
  have hO : ∀ᶠ y in l,y∈O := (nhdsWithin_le_nhds : l≤𝓝 x) (o.eventually_mem hx)
  have hU : ∀ᶠ y in l,y∈U := self_mem_nhdsWithin
  have E : L=ᶠ[l]R := (hU.and hO).mono (fun _ y=>read y)
  have lt : Tendsto L l (𝓝 (L x)) :=
    (Ls.continuousOn.continuousAt (o.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds
  have rt : Tendsto R l (𝓝 (R x)) :=
    (Rs.continuousOn.continuousAt (o.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds
  exact (tendsto_nhds_unique (lt.congr' E) rt).trans (G.2 x hx hr k hk)


theorem actual_native_one_true_gaussian_period_annuls_the_constant_time_derivative_on_its_actual_sheet
    (O : Set SpaceTimeModel) (o : IsOpen O) (f : SpaceTimeModel→ℝ)
    (F : ContDiffOn ℝ ∞ f O)
    (time : ∀ x∈O,∀ t : ℝ,x+t • eAxis 0∈O)
    (P : ℝ) (P₀ : 0<P) (period : ∀ x∈O,axisRead 1 x=0→f (x+P • eAxis 0)=f x)
    (Ft : gncActualTimeFlatOrder O 1 (gncActualTimePartial f))
    (x : SpaceTimeModel) (hx : x∈O) (hr : axisRead 1 x=0) :
    gncActualTimePartial f x=0 := by
  let z := fun t : ℝ=>x+t • eAxis 0
  let r := f ∘ z
  have d (t : ℝ) : HasDerivAt r (gncActualTimePartial f x) t := by
    have D : DifferentiableAt ℝ f (z t) :=
      (((F (z t) (time x hx t)).contDiffAt (o.mem_nhds (time x hx t))).differentiableAt (by simp))
    have H := D.hasFDerivAt.comp_hasDerivAt t (gnc_tangent_affine_derivative x 0 t)
    change HasDerivAt r (gncActualTimePartial f (z t)) t at H
    have R := gnc_actual_time_flat_next_order_makes_same_sheet_radial_word_constant
      O o (gncActualTimePartial f) time 0 Ft x hx hr t
    change gncActualTimePartial f (z t)=gncActualTimePartial f x at R
    rwa [R] at H
  have C : ContinuousOn r (Icc (0:ℝ) P) := fun t _=>(d t).continuousAt.continuousWithinAt
  have S : DifferentiableOn ℝ r (Ioo (0:ℝ) P) := fun t _=>(d t).differentiableAt.differentiableWithinAt
  obtain ⟨t,_,equal⟩ := exists_deriv_eq_slope r P₀ C S
  have R : r P=r 0 := by simpa only [r,z,Function.comp_apply,zero_smul,add_zero] using period x hx hr
  rw [R,sub_self,zero_div] at equal
  exact (d t).deriv.symm.trans equal

theorem actual_native_one_original_periodic_potential_inherits_every_actual_time_flat_order_from_its_true_time_and_radial_covector_rows
    (O : Set SpaceTimeModel) (o : IsOpen O) (f : SpaceTimeModel→ℝ)
    (F : ContDiffOn ℝ ∞ f O)
    (time : ∀ x∈O,∀ t : ℝ,x+t • eAxis 0∈O)
    (P : ℝ) (P₀ : 0<P) (period : ∀ x∈O,axisRead 1 x=0→f (x+P • eAxis 0)=f x)
    (Ft : gncActualTimeFlatOrder O 1 (gncActualTimePartial f))
    (Fr : ∀ n,gncActualTimeFlatOrder O n (fun z=>chartPartial f z 1)) :
    ∀ n,gncActualTimeFlatOrder O n f := by
  intro n
  refine ⟨F,fun x hx hr j jn=>?_⟩
  cases j with
  | zero =>
    exact actual_native_one_true_gaussian_period_annuls_the_constant_time_derivative_on_its_actual_sheet
      O o f F time P P₀ period Ft x hx hr
  | succ j =>
    let u := gncActualTimePartial f
    have us : ContDiffOn ℝ ∞ u O := gnc_actual_smooth_partial_on_open _ O o F 0
    have commute : EqOn (fun z=>chartPartial u z 1)
        (gncActualTimePartial (fun z=>chartPartial f z 1)) O := by
      intro z hz
      exact EMClassification.Tod3.ChartCovariance.actual_scalarChartPartial_second_symm f z
        ((F.contDiffAt (o.mem_nhds hz)).of_le (by simp)) 1 0
    have zero : gncRealSheetVanishBelow O (fun z=>chartPartial u z 1) n :=
      gnc_actual_real_sheet_filtration_preserved_by_open_germ _ _ O o commute n (Fr n).2
    change chartPartial (gncActualRealRadialWord j u) x 1=0
    exact (gnc_actual_radial_word_commutes_with_coordinate_derivative u O o us j 1 hx).trans
      (zero x hx hr j ((Nat.lt_succ_self j).trans jn))

theorem actual_native_the_original_periodic_potential_differs_from_its_own_finite_clock_profile_by_a_radially_flat_remainder
    (O : Set SpaceTimeModel) (o : IsOpen O) (f : SpaceTimeModel→ℝ)
    (F : ContDiffOn ℝ ∞ f O)
    (time : ∀ x∈O,∀ t : ℝ,x+t • eAxis 0∈O)
    (P : ℝ) (P₀ : 0<P) (period : ∀ x∈O,axisRead 1 x=0→f (x+P • eAxis 0)=f x)
    (Ft : gncActualTimeFlatOrder O 1 (gncActualTimePartial f))
    (Fr : ∀ n,gncActualTimeFlatOrder O n (fun z=>chartPartial f z 1)) :
    ∀ n,gncRealSheetVanishBelow O (fun z=>f z-f (gncActualGaussianEraseTime z)) n :=
  gnc_actual_periodic_minus_same_time_zero_is_radially_flat O o f time
    (actual_native_one_original_periodic_potential_inherits_every_actual_time_flat_order_from_its_true_time_and_radial_covector_rows
      O o f F time P P₀ period Ft Fr)


theorem actual_native_the_original_written_Killing_covector_reads_the_same_four_lowered_slots
    (g : Cov2) (T : SpaceTimeModel→SpaceTimeModel) (y : SpaceTimeModel) (i : Ix4) :
    writtenKillingOne g T y i=∑ j : Ix4,T y j*g y j i := by
  rw [writtenKillingOne,chartB_eval]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single i]
  · simp [eAxis, mul_comm]
  · intro b _ nb
    simp [eAxis,nb]
  · intro hi
    exact (hi (Finset.mem_univ _)).elim


theorem actual_native_the_same_raw_Gaussian_Killing_exterior_is_time_flat_from_one_additional_actual_radial_order
    (G : Cov2) (T : SpaceTimeModel→SpaceTimeModel)
    (O : Set SpaceTimeModel) (o : IsOpen O) (n : ℕ)
    (G₀ : ∀ a b,gncActualTimeFlatOrder O (n+1) (fun x=>G x a b))
    (T₀ : ∀ a,gncActualTimeFlatOrder O (n+1) (fun x=>T x a)) (i j : Ix4) :
    gncActualTimeFlatOrder O n (fun x=>writtenKillingTwo G T x i j) := by
  have lower (a : Ix4) : gncActualTimeFlatOrder O (n+1) (fun x=>writtenKillingOne G T x a) := by
    simp_rw [actual_native_the_original_written_Killing_covector_reads_the_same_four_lowered_slots]
    exact gnc_actual_time_flat_finite_sum Finset.univ _ O o (n+1)
      (fun k _=>gnc_actual_time_flat_mul _ _ O o (n+1) (T₀ k) (G₀ k a))
  have h (a b : Ix4) : gncActualTimeFlatOrder O n
      (fun x=>chartPartial (fun y=>writtenKillingOne G T y b) x a) := by
    refine gnc_actual_time_flat_coordinate_derivative _ O o (n+1) a (lower b) n ?_
    split_ifs
    · exact le_rfl
    · exact Nat.le_succ n
  exact gnc_actual_time_flat_sub _ _ O o n (h i j) (h j i)

theorem actual_native_original_periodic_single_sheet_Maxwell_and_corrected_Killing_rows_pay_all_three_same_potential_time_orders_from_only_the_true_inward_side
    (G F : Cov2) (T : SpaceTimeModel→SpaceTimeModel) (s : ℝ)
    (O U : Set SpaceTimeModel) (o : IsOpen O) (u : IsOpen U)
    (side : ∀ x∈O,axisRead 1 x=0→x∈closure U)
    (time : ∀ x∈O,∀ t : ℝ,x+t • eAxis 0∈O)
    (P : ℝ) (P₀ : 0<P)
    (e b ψ : SpaceTimeModel→ℝ)
    (es : ContDiffOn ℝ ∞ e O) (bs : ContDiffOn ℝ ∞ b O) (ψs : ContDiffOn ℝ ∞ ψ O)
    (eP : ∀ x∈O,axisRead 1 x=0→e (x+P • eAxis 0)=e x)
    (bP : ∀ x∈O,axisRead 1 x=0→b (x+P • eAxis 0)=b x)
    (ψP : ∀ x∈O,axisRead 1 x=0→ψ (x+P • eAxis 0)=ψ x)
    (G₀ : ∀ n a b,gncActualTimeFlatOrder O n (fun x=>G x a b))
    (F₀ : ∀ n a b,gncActualTimeFlatOrder O n (fun x=>F x a b))
    (T₀ : ∀ n a,gncActualTimeFlatOrder O n (fun x=>T x a))
    (lor : ∀ x∈O,(G x).det<0) :
    let E := contractTwo (fun y a=>T y a) F
    let B := contractTwo (fun y a=>T y a) (writtenFixedHodge G F s)
    let K := contractTwo (fun y a=>T y a) (writtenFixedHodge G (writtenKillingTwo G T) s)
    (∀ i,EqOn (fun x=>chartPartial e x i) (fun x=>E x i) (U∩O)) →
    (∀ i,EqOn (fun x=>chartPartial b x i) (fun x=>B x i) (U∩O)) →
    (∀ i,EqOn (fun x=>chartPartial ψ x i) (fun x=>K x i-2*(e x*B x i-b x*E x i)) (U∩O)) →
    ∀ n,(gncActualTimeFlatOrder O n e ∧ gncActualTimeFlatOrder O n b ∧ gncActualTimeFlatOrder O n ψ) := by
  intro E B K dE dB dK
  have realE (n : ℕ) (i : Ix4) : gncActualTimeFlatOrder O n (fun x=>E x i) :=
    actual_native_original_time_flat_same_contraction_with_the_stationary_generator T F O o n (T₀ n) (F₀ n) i
  have imagB (n : ℕ) (i : Ix4) : gncActualTimeFlatOrder O n (fun x=>B x i) :=
    actual_native_original_time_flat_same_contraction_with_the_stationary_generator T
      (writtenFixedHodge G F s) O o n (T₀ n)
      (actual_native_original_time_flat_same_ambient_Hodge G F s O o n (G₀ n) (F₀ n) lor) i
  have kRow (n : ℕ) (i : Ix4) : gncActualTimeFlatOrder O n (fun x=>K x i) :=
    actual_native_original_time_flat_same_contraction_with_the_stationary_generator T
      (writtenFixedHodge G (writtenKillingTwo G T) s) O o n (T₀ n)
      (actual_native_original_time_flat_same_ambient_Hodge G (writtenKillingTwo G T) s O o n
        (G₀ n) (actual_native_the_same_raw_Gaussian_Killing_exterior_is_time_flat_from_one_additional_actual_radial_order
          G T O o n (G₀ (n+1)) (T₀ (n+1))) lor) i
  have eRow (n : ℕ) (i : Ix4) : gncActualTimeFlatOrder O n (fun x=>chartPartial e x i) :=
    actual_native_all_time_flat_jet_rows_transfer_to_the_same_original_sheet_from_its_open_side_alone
      O U o u side _ _ (gnc_actual_smooth_partial_on_open _ O o es i) (dE i) n (realE n i)
  have bRow (n : ℕ) (i : Ix4) : gncActualTimeFlatOrder O n (fun x=>chartPartial b x i) :=
    actual_native_all_time_flat_jet_rows_transfer_to_the_same_original_sheet_from_its_open_side_alone
      O U o u side _ _ (gnc_actual_smooth_partial_on_open _ O o bs i) (dB i) n (imagB n i)
  have eFlat := actual_native_one_original_periodic_potential_inherits_every_actual_time_flat_order_from_its_true_time_and_radial_covector_rows
    O o e es time P P₀ eP (eRow 1 0) (fun n=>eRow n 1)
  have bFlat := actual_native_one_original_periodic_potential_inherits_every_actual_time_flat_order_from_its_true_time_and_radial_covector_rows
    O o b bs time P P₀ bP (bRow 1 0) (fun n=>bRow n 1)
  have row (n : ℕ) (i : Ix4) : gncActualTimeFlatOrder O n
      (fun x=>K x i-2*(e x*B x i-b x*E x i)) :=
    gnc_actual_time_flat_sub _ _ O o n (kRow n i)
      (gnc_actual_time_flat_mul _ _ O o n (gnc_actual_time_flat_const O n 2)
        (gnc_actual_time_flat_sub _ _ O o n
          (gnc_actual_time_flat_mul _ _ O o n (eFlat n) (imagB n i))
          (gnc_actual_time_flat_mul _ _ O o n (bFlat n) (realE n i))))
  have ψRow (n : ℕ) (i : Ix4) : gncActualTimeFlatOrder O n (fun x=>chartPartial ψ x i) :=
    actual_native_all_time_flat_jet_rows_transfer_to_the_same_original_sheet_from_its_open_side_alone
      O U o u side _ _ (gnc_actual_smooth_partial_on_open _ O o ψs i) (dK i) n (row n i)
  have ψFlat := actual_native_one_original_periodic_potential_inherits_every_actual_time_flat_order_from_its_true_time_and_radial_covector_rows
    O o ψ ψs time P P₀ ψP (ψRow 1 0) (fun n=>ψRow n 1)
  exact fun n=>⟨eFlat n,bFlat n,ψFlat n⟩


#print axioms actual_native_the_same_raw_Gaussian_Killing_exterior_is_time_flat_from_one_additional_actual_radial_order
#print axioms actual_native_original_periodic_single_sheet_Maxwell_and_corrected_Killing_rows_pay_all_three_same_potential_time_orders_from_only_the_true_inward_side
end
end EMClassification.C30RSeatEnds.OriginalPotentialJets
