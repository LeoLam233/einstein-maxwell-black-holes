import C30RTod5TheSameMovingSharpJetPaysTheActualFinalHorizontalLapseR3

/-! On the actual retained DOC rooms the genuine Ernst factor is jointly
smooth and positive on the whole closed deformation family.  Its
existential compact lower bound, not an extra normalized model, converts
the physical contact gap of the very same graph into the pressure floor
used to select the one reference clock. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem c30rTod2_one_actual_retained_compact_stationary_room_has_a_positive_floor_for_its_own_original_source_L_on_the_whole_closed_family
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (K : Set SpaceTimeModel) (Kc : IsCompact K)
    (src : ∀ z∈K,c30rInsideSource H p z)
    (f1 : ∀ z∈K,c30rOriginalF H (c30rSourceRoom D p z)<1) :
    ∃ a:ℝ,0<a ∧ ∀ z∈K,∀ s∈Icc (0:ℝ) 1,a≤c30rSourceL D Q p s z := by
  classical
  let B : Set (ℝ×SpaceTimeModel) := Icc (0:ℝ) 1 ×ˢ K
  let L : ℝ×SpaceTimeModel→ℝ := fun z=>c30rSourceL D Q p z.1 z.2
  have Bc : IsCompact B := isCompact_Icc.prod Kc
  have into : B⊆c30rTod5ActualOpenRawSharpRoom D Q p := by
    rintro ⟨s,z⟩ h
    exact c30rTod5_the_closed_actual_parameter_interval_lives_inside_one_genuinely_open_original_metric_room_where_expected
      D Q p z (src z h.2) s h.1 (Or.inr (f1 z h.2))
  obtain ⟨LC,Lp⟩ :=
    c30rTod5_the_same_original_sharp_open_room_carries_its_jointly_smooth_true_positive_L D Q p
  by_cases non : B.Nonempty
  · obtain ⟨m,hm,min⟩ := Bc.exists_isMinOn non (LC.continuousOn.mono into)
    have hp : 0<L m := Lp m (into hm)
    refine ⟨L m,hp,?_⟩
    intro z hz s hs
    have got : (s,z)∈B := ⟨hs,hz⟩
    change L m≤L (s,z)
    exact min got
  · exact ⟨1,zero_lt_one,fun z hz s hs=>(non ⟨(s,z),hs,hz⟩).elim⟩

theorem c30rTod2_the_nonnegative_weighted_contact_of_each_actual_native_graph_pays_one_true_pressure_floor_across_all_its_fixed_retained_core_rooms
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    {I:Type*} [Fintype I] (p : I→C30RBase H) (K : I→Set SpaceTimeModel)
    (Kc : ∀ i,IsCompact (K i)) (src : ∀ i z,z∈K i→c30rInsideSource H (p i) z)
    (f1 : ∀ i z,z∈K i→c30rOriginalF H (c30rSourceRoom D (p i) z)<1)
    (b : ℝ) (b₀ : 0≤b) (b₁ : b<1) :
    ∃ c:ℝ,0<c ∧ ∀ i z,z∈K i→∀ s∈Icc (0:ℝ) b,∀ P:ℝ,0<P→
      0≤(1+s)^4/4-(1-s^2)*(c30rSourceL D Q (p i) s z)^((2:ℝ)/3)/P →
      c≤P := by
  classical
  choose A Ap Aread using fun i=>
    c30rTod2_one_actual_retained_compact_stationary_room_has_a_positive_floor_for_its_own_original_source_L_on_the_whole_closed_family
      D Q (p i) (K i) (Kc i) (src i) (f1 i)
  let a := (1+∑i:I,(A i)⁻¹)⁻¹
  have S : 0<1+∑i:I,(A i)⁻¹ :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun i _=>inv_nonneg.mpr (Ap i).le))
  have ap : 0<a := inv_pos.mpr S
  have aA (i:I) : a≤A i := by
    have h : (A i)⁻¹≤1+∑j:I,(A j)⁻¹ :=
      (Finset.single_le_sum (fun j _=>inv_nonneg.mpr (Ap j).le) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    simpa only [a,inv_inv] using (inv_le_inv₀ S (inv_pos.mpr (Ap i))).mpr h
  let c := (1-b^2)*a^((2:ℝ)/3)/4
  have bp : 0<1-b^2 := by nlinarith only [mul_pos (sub_pos.mpr b₁) (show 0<1+b by linarith)]
  have cp : 0<c := div_pos (mul_pos bp (Real.rpow_pos_of_pos ap _)) (by norm_num)
  refine ⟨c,cp,?_⟩
  intro i z hz s hs P Pp gap
  let L := c30rSourceL D Q (p i) s z
  have low : a≤L := (aA i).trans (Aread i z hz s ⟨hs.1,hs.2.trans b₁.le⟩)
  have coeff : 1-b^2≤1-s^2 := sub_le_sub_left (pow_le_pow_left₀ hs.1 hs.2 2) _
  have scale : a^((2:ℝ)/3)≤L^((2:ℝ)/3) :=
    Real.rpow_le_rpow ap.le low (by norm_num)
  have prod : (1-b^2)*a^((2:ℝ)/3)≤(1-s^2)*L^((2:ℝ)/3) :=
    mul_le_mul coeff scale (Real.rpow_nonneg ap.le _) (bp.le.trans coeff)
  have core : (1-s^2)*L^((2:ℝ)/3)≤(1+s)^4/4*P :=
    (div_le_iff₀ Pp).mp (sub_nonneg.mp gap)
  have top : (1+s)^4/4≤4 := by
    have h := pow_le_pow_left₀ (show 0≤1+s by linarith only [hs.1])
      (show 1+s≤(2:ℝ) by linarith only [hs.2,b₁]) 4
    norm_num at h
    linarith only [h]
  dsimp only [c]
  linarith only [prod,core,mul_le_mul_of_nonneg_right top Pp.le]

#print axioms c30rTod2_one_actual_retained_compact_stationary_room_has_a_positive_floor_for_its_own_original_source_L_on_the_whole_closed_family
#print axioms c30rTod2_the_nonnegative_weighted_contact_of_each_actual_native_graph_pays_one_true_pressure_floor_across_all_its_fixed_retained_core_rooms
end
end EMClassification.Tod4
