import C30RLead14NativeFiniteOldPriceR2
import C30RTod5ActualCompactClockReserveR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem c30rTod5_fixed_clock_bank_bounded
    {X Kι : Type*} [TopologicalSpace X] [Fintype Kι]
    (K U : Set X) (Kc : IsCompact K) (KU : K⊆U)
    (f : Kι→X→ℝ) (F : ∀ i,ContinuousOn (f i) U) :
    ∃ a : ℝ,0≤a ∧ ∀ i z,z∈K→|f i z|≤a := by
  classical
  by_cases h : K.Nonempty
  · have t (i : Kι) : ∃ a : ℝ,0≤a ∧ ∀ z∈K,|f i z|≤a := by
      obtain ⟨z,Z,M⟩ := Kc.exists_isMaxOn h ((F i).mono KU).abs
      exact ⟨|f i z|,abs_nonneg _,fun p P=>M P⟩
    choose a a0 A using t
    refine ⟨∑ i,a i,Finset.sum_nonneg (fun i _=>a0 i),?_⟩
    intro i z Z
    exact (A i z Z).trans (Finset.single_le_sum (fun j _=>a0 j) (Finset.mem_univ i))
  · exact ⟨0,le_rfl,fun i p P=>(h ⟨p,P⟩).elim⟩

private theorem c30rTod5_fixed_clock_joint_fibre_derivative
    (F : (ℝ×SpaceTimeModel)→ℝ) (U : Set (ℝ×SpaceTimeModel)) (Uo : IsOpen U)
    (S : ContDiffOn ℝ ∞ F U) (v : SpaceTimeModel) :
    ContDiffOn ℝ ∞
      (fun z : ℝ×SpaceTimeModel=>normActualOrdinaryPartial (fun x=>F (z.1,x)) v z.2) U := by
  have d := S.fderiv_of_isOpen Uo (m:=∞) (by simp)
  refine (d.clm_apply (contDiffOn_const (c:=((0,v):ℝ×SpaceTimeModel)))).congr ?_
  intro z Z
  let j : SpaceTimeModel→ℝ×SpaceTimeModel := fun y=>(z.1,y)
  have J : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ SpaceTimeModel) z.2 :=
    (hasFDerivAt_const (c:=z.1) z.2).prodMk (hasFDerivAt_id z.2)
  have D := ((S.contDiffAt (Uo.mem_nhds Z)).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (F∘j) z.2 v=(fderiv ℝ F z) (0,v)
  exact congrArg (fun A : SpaceTimeModel→L[ℝ]ℝ=>A v) (D.comp z.2 J).fderiv

/-- The compact reserve needed for sharp continuation is bought by
one FIXED comparison graph's true time, including its nonzero second
and third derivatives. The heights of the varying graphs do not
enter the tensor or clock derivatives in this estimate. The original
stationary time itself is not assumed temporal. -/
theorem c30rTod5_one_fixed_actual_temporal_clock_pays_all_original_ambient_jets_on_each_compact_sharp_room
    (G : ℝ→Cov2) (σ : SpaceTimeModel→ℝ) (U K : Set (ℝ×SpaceTimeModel))
    (Uo : IsOpen U) (Kc : IsCompact K) (KU : K⊆U)
    (gs : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) U)
    (gd : ∀ z∈U,IsUnit (G z.1 z.2).det)
    (sigS : ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>σ z.2) U)
    (Tem : ∀ z∈U,0<graphActualClockSquare (G z.1) σ z.2) :
    ∃ a b c L : ℝ,0≤a∧0≤b∧0≤c∧0<L ∧
      ∀ z∈K,C30RLead14OriginalWeightedReserve (G z.1) σ z.2 a b c L := by
  let A : ℝ×SpaceTimeModel→Matrix Ix4 Ix4 ℝ := fun z=>G z.1 z.2
  let q : ℝ×SpaceTimeModel→ℝ := fun z=>graphActualClockSquare (G z.1) σ z.2
  let cov (i : Ix4) (z : ℝ×SpaceTimeModel) := graphActualClockCovector σ z.2 i
  let sd (i j : Ix4) (z : ℝ×SpaceTimeModel) :=
    normActualOrdinaryPartial (fun x=>graphActualClockCovector σ x i) (eAxis j) z.2
  let sdd (i j k : Ix4) (z : ℝ×SpaceTimeModel) :=
    normActualOrdinaryPartial (fun x=>normActualOrdinaryPartial (fun y=>graphActualClockCovector σ y i)
      (eAxis j) x) (eAxis k) z.2
  have I (i j : Ix4) : ContinuousOn (fun z=>(A z)⁻¹ i j) U :=
    (actualMatrix_inverse_coefficient_contDiffOn U A gs (fun z Z=>(gd z Z).ne_zero) i j).continuousOn
  have d₁ (i j v : Ix4) : ContDiffOn ℝ ∞
      (fun z : ℝ×SpaceTimeModel=>graphMetricD (G z.1) z.2 (eAxis v) i j) U :=
    c30rTod5_fixed_clock_joint_fibre_derivative _ U Uo (gs i j) (eAxis v)
  have d₂ (i j v w : Ix4) : ContDiffOn ℝ ∞
      (fun z : ℝ×SpaceTimeModel=>graphMetricDD (G z.1) z.2 (eAxis v) (eAxis w) i j) U :=
    c30rTod5_fixed_clock_joint_fibre_derivative _ U Uo (d₁ i j v) (eAxis w)
  have cS (i : Ix4) : ContDiffOn ℝ ∞ (cov i) U :=
    c30rTod5_fixed_clock_joint_fibre_derivative _ U Uo sigS (eAxis i)
  have sdS (i j : Ix4) : ContDiffOn ℝ ∞ (sd i j) U :=
    c30rTod5_fixed_clock_joint_fibre_derivative _ U Uo (cS i) (eAxis j)
  have sddS (i j k : Ix4) : ContDiffOn ℝ ∞ (sdd i j k) U :=
    c30rTod5_fixed_clock_joint_fibre_derivative _ U Uo (sdS i j) (eAxis k)
  have qc : ContinuousOn q U := by
    change ContinuousOn (fun z=> -dotProduct (fun i=>cov i z) ((A z)⁻¹ *ᵥ (fun i=>cov i z))) U
    simp only [Matrix.mulVec,dotProduct]
    exact (continuousOn_finset_sum _ (fun i _=>(cS i).continuousOn.mul
      (continuousOn_finset_sum _ (fun j _=>(I i j).mul (cS j).continuousOn)))).neg
  obtain ⟨a0,a0p,V0⟩ := c30rTod5_fixed_clock_bank_bounded K U Kc KU
    (fun (k : Ix4×Ix4) z=>A z k.1 k.2) (fun k=>(gs k.1 k.2).continuousOn)
  obtain ⟨a1,a1p,V1⟩ := c30rTod5_fixed_clock_bank_bounded K U Kc KU
    (fun (k : Ix4×Ix4×Ix4) z=>graphMetricD (G z.1) z.2 (eAxis k.2.2) k.1 k.2.1)
    (fun k=>(d₁ k.1 k.2.1 k.2.2).continuousOn)
  obtain ⟨a2,a2p,V2⟩ := c30rTod5_fixed_clock_bank_bounded K U Kc KU
    (fun (k : Ix4×Ix4×Ix4×Ix4) z=>graphMetricDD (G z.1) z.2 (eAxis k.2.2.1) (eAxis k.2.2.2) k.1 k.2.1)
    (fun k=>(d₂ k.1 k.2.1 k.2.2.1 k.2.2.2).continuousOn)
  obtain ⟨b,bp,VB⟩ := c30rTod5_fixed_clock_bank_bounded K U Kc KU
    (fun (k : Ix4×Ix4) z=>(A z)⁻¹ k.1 k.2) (fun k=>I k.1 k.2)
  obtain ⟨c0,c0p,W0⟩ := c30rTod5_fixed_clock_bank_bounded K U Kc KU cov (fun i=>(cS i).continuousOn)
  obtain ⟨c1,c1p,W1⟩ := c30rTod5_fixed_clock_bank_bounded K U Kc KU
    (fun (k : Ix4×Ix4)=>sd k.1 k.2) (fun k=>(sdS k.1 k.2).continuousOn)
  obtain ⟨c2,c2p,W2⟩ := c30rTod5_fixed_clock_bank_bounded K U Kc KU
    (fun (k : Ix4×Ix4×Ix4)=>sdd k.1 k.2.1 k.2.2) (fun k=>(sddS k.1 k.2.1 k.2.2).continuousOn)
  obtain ⟨L,Lp,low⟩ : ∃ L : ℝ,0<L∧∀ z∈K,L≤q z := by
    by_cases H : K.Nonempty
    · obtain ⟨z,Z,M⟩ := Kc.exists_isMinOn H (qc.mono KU)
      exact ⟨q z,Tem z (KU Z),fun x X=>M X⟩
    · exact ⟨1,zero_lt_one,fun x X=>(H ⟨x,X⟩).elim⟩
  refine ⟨a0+a1+a2,b,c0+c1+c2,L,by positivity,bp,by positivity,Lp,?_⟩
  intro z Z
  refine ⟨by positivity,bp,by positivity,Lp,low z Z,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    exact (V0 (i,j) z Z).trans (by linarith only [a1p,a2p])
  · exact fun i j=>VB (i,j) z Z
  · intro i v j
    exact (V1 (v,j,i) z Z).trans (by linarith only [a0p,a2p])
  · intro i l v j
    exact (V2 (v,j,i,l) z Z).trans (by linarith only [a0p,a1p])
  · intro i
    exact (W0 i z Z).trans (by linarith only [c1p,c2p])
  · intro i v
    exact (W1 (i,v) z Z).trans (by linarith only [c0p,c2p])
  · intro i v w
    exact (W2 (i,v,w) z Z).trans (by linarith only [c0p,c1p])

/-- Move the physical weighted-angle price back to the original
finite graph's genuine affine tilt. The observer is the normalized
gradient of the actual fixed comparison clock, not the (possibly
nontemporal) old stationary coordinate. The common future sign
comes from evaluating THAT clock on the genuine tilt. -/
theorem c30rTod5_the_true_fixed_comparison_angle_produces_the_original_affine_graph_price
    (G : Cov2) (σ : SpaceTimeModel→ℝ) (u : SpaceModel→ℝ)
    (v y : SpaceModel) (A C₀ C₁ M δ : ℝ)
    (M0 : 0≤M) (δ0 : 0<δ) :
    let p := c30rLead14OldGraphEvent u y
    let V := graphActualTemporalObserver G σ p
    let n := stationaryGraphNormalCoord G (c30rLead14OldGraphSlope u) p
    let W := actualAxisRepack.symm (1,v)
    (G p).transpose=G p → IsUnit (G p).det →
    0<graphActualClockSquare G σ p →
    0<stationaryGraphPressure G (c30rLead14OldGraphSlope u) p →
    (∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,chartB G p a b=graphMinkowskiPair (J a) (J b)) →
    chartB G p W W≤ -δ^2 →
    (∀ i k,|G p i k|≤A) → (∀ i,|((G p)⁻¹) i i|≤C₀) →
    actualGraphWrittenCoordinateBound C₁ V →
    0<fderiv ℝ σ p W →
    0< -chartB G p n V → -chartB G p n V≤M →
    C30RLead14OneActualOldGraphNormalPrice G u v y A (Real.sqrt (2*(C₀+2*C₁^2))*M) δ := by
  intro p V n W S D Q0 P F time g inv Vc wdf npos nprice
  let Q := graphActualClockSquare G σ p
  have Vu : chartB G p V V= -1 := actualGraph_temporalObserver_unit G σ p D Q0
  have iv : ((G p)⁻¹).transpose=(G p)⁻¹ := by rw [Matrix.transpose_nonsing_inv,S]
  have nu : chartB G p n n= -1 :=
    actualGraph_written_same_physical_normal_is_unit G (c30rLead14OldGraphSlope u) p S D iv P
  have sy : ∀ i k,G p i k=G p k i := by
    intro i k
    exact (congrFun (congrFun S i) k).symm
  have sym := c30rLead14_written_symm_of_same_matrix G p n V sy
  have ang := c30rLead14_real_weighted_angle_pays_coordinate_price_for_its_normal G p V n D S F Vu nu
    C₀ C₁ M M0 Vc inv (sym ▸ npos.le) (sym ▸ nprice)
  have ndf : 0<fderiv ℝ σ p n := by
    have z := c30rLead14_actual_clock_observer_pairs_with_the_original_clock G σ p n D
    change chartB G p n V= -Q^(-(1/2):ℝ)*fderiv ℝ σ p n at z
    by_contra! nd
    have u := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.rpow_pos_of_pos Q0 (-(1/2):ℝ)).le) nd
    linarith only [z,u,npos]
  obtain ⟨J,JJ⟩ := F
  have nt : chartB G p n n<0 := by rw [nu]; norm_num
  have wt : chartB G p W W<0 := time.trans_lt (neg_lt_zero.mpr (sq_pos_of_pos δ0))
  exact ⟨S,D,P,g,ang,time,c30rLead14_original_clock_positivity_produces_a_common_future_Lorentz_frame
    G σ p n W D Q0 J JJ nt wt ndf wdf⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_one_fixed_actual_temporal_clock_pays_all_original_ambient_jets_on_each_compact_sharp_room
#print axioms EMClassification.Tod4.c30rTod5_the_true_fixed_comparison_angle_produces_the_original_affine_graph_price
