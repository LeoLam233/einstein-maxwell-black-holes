import C30RLead14TrueClockTiltR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem c30rLead14_joint_written_old_family_chooses_one_regular_tilt_before_its_graphs
    (G : ℝ→Cov2) (U : Set (ℝ×SpaceTimeModel)) (Uo : IsOpen U)
    (gS : ∀ i l,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i l) U)
    (s : ℝ) (p : SpaceTimeModel) (Y : (s,p)∈U)
    (D : IsUnit (G s p).det) (T : (G s p)⁻¹ 0 0<0) :
    ∃ (v : SpaceModel) (δ A : ℝ),0<δ∧0<A ∧
      ∀ᶠ z in 𝓝 (s,p),
        chartB (G z.1) z.2 (actualAxisRepack.symm (1,v)) (actualAxisRepack.symm (1,v))≤ -δ^2 ∧
        ∀ i l,|G z.1 z.2 i l|≤A := by
  obtain ⟨v,V⟩ := c30rLead14_own_temporal_clock_chooses_one_genuine_constant_tilt (G s) p D T
  let W := actualAxisRepack.symm (1,v)
  let F := fun z : ℝ×SpaceTimeModel=>chartB (G z.1) z.2 W W
  let δ := Real.sqrt (-F (s,p)/2)
  have fn : F (s,p)<0 := V
  have c0 : 0< -F (s,p)/2 := by linarith only [fn]
  have δ0 : 0<δ := Real.sqrt_pos.mpr c0
  have δ2 : δ^2= -F (s,p)/2 := Real.sq_sqrt c0.le
  let A := 1+∑ i : Ix4,∑ j : Ix4,|G s p i j|
  have A0 : 0<A := by
    dsimp only [A]
    positivity
  refine ⟨v,δ,A,δ0,A0,?_⟩
  have FC : ContinuousAt F (s,p) := by
    change ContinuousAt (fun z : ℝ×SpaceTimeModel=>chartB (G z.1) z.2 W W) (s,p)
    simp_rw [chartB_eval]
    have C (i j : Ix4) : ContDiffAt ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j*(W i*W j)) (s,p) :=
      ((gS i j).contDiffAt (Uo.mem_nhds Y)).mul contDiffAt_const
    exact (ContDiffAt.sum (fun i _=>ContDiffAt.sum (fun j _=>C i j))).continuousAt
  have E : ∀ᶠ z in 𝓝 (s,p),F z< -δ^2 := FC.tendsto.eventually
    (Iio_mem_nhds (by rw [δ2]; linarith only [fn]))
  have C : ∀ᶠ z : ℝ×SpaceTimeModel in 𝓝 (s,p),∀ i l,|G z.1 z.2 i l|<A := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro l
    have ord : |G s p i l|≤∑ a : Ix4,∑ b : Ix4,|G s p a b| :=
      (Finset.single_le_sum (fun j (_ : j∈Finset.univ)=>abs_nonneg (G s p i j))
        (Finset.mem_univ l)).trans (Finset.single_le_sum
          (fun j (_ : j∈Finset.univ)=>
           Finset.sum_nonneg (fun k (_ : k∈Finset.univ)=>abs_nonneg (G s p j k)))
          (Finset.mem_univ i))
    have lt : |G s p i l|<A := by dsimp only [A]; linarith only [ord]
    exact (((gS i l).continuousOn.continuousAt (Uo.mem_nhds Y)).abs).tendsto.eventually (Iio_mem_nhds lt)
  filter_upwards [E,C] with z e c
  exact ⟨e.le,fun i l=>(c i l).le⟩

/-- There is no separately assumed normal-coordinate bound or choice
of Lorentz time-sheet for the future normal. Both come from the same
old temporal metric and its one weighted angle. -/
theorem c30rLead14_true_old_weighted_angle_and_axis_pay_original_finite_graph_price
    (G : Cov2) (u : SpaceModel→ℝ) (v y : SpaceModel) (A C₀ C₁ M δ : ℝ)
    (M0 : 0≤M) (δ0 : 0<δ)
    (S : (G (c30rLead14OldGraphEvent u y)).transpose=G (c30rLead14OldGraphEvent u y))
    (D : IsUnit (G (c30rLead14OldGraphEvent u y)).det)
    (T : (G (c30rLead14OldGraphEvent u y))⁻¹ 0 0<0)
    (P : 0<stationaryGraphPressure G (c30rLead14OldGraphSlope u) (c30rLead14OldGraphEvent u y))
    (F : ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,chartB G (c30rLead14OldGraphEvent u y) a b=graphMinkowskiPair (J a) (J b))
    (time : chartB G (c30rLead14OldGraphEvent u y)
      (actualAxisRepack.symm (1,v)) (actualAxisRepack.symm (1,v))≤ -δ^2)
    (g : ∀ i l,|G (c30rLead14OldGraphEvent u y) i l|≤A)
    (inv : ∀ i,|((G (c30rLead14OldGraphEvent u y))⁻¹) i i|≤C₀) :
    let p := c30rLead14OldGraphEvent u y
    let V := graphActualTemporalObserver G (axisRead 0) p
    let n := stationaryGraphNormalCoord G (c30rLead14OldGraphSlope u) p
    actualGraphWrittenCoordinateBound C₁ V →
    0< -chartB G p n V → -chartB G p n V≤M →
    C30RLead14OneActualOldGraphNormalPrice G u v y A (Real.sqrt (2*(C₀+2*C₁^2))*M) δ := by
  intro p V n Vc npos nprice
  let W := actualAxisRepack.symm (1,v)
  let σ : SpaceTimeModel→ℝ := axisRead 0
  let Q := graphActualClockSquare G σ p
  have Q0 : 0<Q := by
    change 0<graphActualClockSquare G (axisRead 0) p
    rw [c30rLead14_written_time_axis_square_is_the_true_inverse_slot]
    exact neg_pos.mpr T
  have Vu : chartB G p V V= -1 := actualGraph_temporalObserver_unit G σ p D Q0
  have iv : ((G p)⁻¹).transpose=(G p)⁻¹ := by rw [Matrix.transpose_nonsing_inv,S]
  have nu : chartB G p n n= -1 :=
    actualGraph_written_same_physical_normal_is_unit G (c30rLead14OldGraphSlope u) p S D iv P
  have sy : ∀ i l,G p i l=G p l i := by
    intro i l
    exact (congrFun (congrFun S i) l).symm
  have sym := c30rLead14_written_symm_of_same_matrix G p n V sy
  have ang := c30rLead14_real_weighted_angle_pays_coordinate_price_for_its_normal G p V n D S F Vu nu
    C₀ C₁ M M0 Vc inv (sym ▸ npos.le) (sym ▸ nprice)
  have ndf : 0<fderiv ℝ σ p n := by
    have z := c30rLead14_actual_clock_observer_pairs_with_the_original_clock G σ p n D
    change chartB G p n V= -Q^(-(1/2):ℝ)*fderiv ℝ σ p n at z
    by_contra! nd
    have x := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.rpow_pos_of_pos Q0 (-(1/2):ℝ)).le) nd
    linarith only [z,x,npos]
  have wdf : 0<fderiv ℝ σ p W := by
    unfold σ
    rw [ContinuousLinearMap.fderiv]
    change (actualAxisRepack.symm (1,v)) 0>0
    rw [(c30rLead14_actualAxisRepack_symm_reads_all_slots (1,v)).1]
    norm_num
  obtain ⟨J,Jread⟩ := F
  have nt : chartB G p n n<0 := by rw [nu]; norm_num
  have wt : chartB G p W W<0 := time.trans_lt (neg_lt_zero.mpr (sq_pos_of_pos δ0))
  exact ⟨S,D,P,g,ang,time,c30rLead14_original_clock_positivity_produces_a_common_future_Lorentz_frame
    G σ p n W D Q0 J Jread nt wt ndf wdf⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_joint_written_old_family_chooses_one_regular_tilt_before_its_graphs
#print axioms EMClassification.Tod4.c30rLead14_true_old_weighted_angle_and_axis_pay_original_finite_graph_price
