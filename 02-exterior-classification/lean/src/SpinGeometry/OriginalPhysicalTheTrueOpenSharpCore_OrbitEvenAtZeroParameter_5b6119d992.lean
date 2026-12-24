import C30RSeatSpin.OriginalPhysicalTheSameLatePhysicalGraphPaysItsOwnFutureComparisonClockThroughoutOneTrueSharpBandR2

/-! An original true core coordinate room is a whole stationary
product over the same genuine angular-space chart. The jointly
smooth sharp family therefore has one open parameter/orbit room
including the endpoint zero and every original physical time. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

private theorem c30rTod2_stationary_four_columns_keep_each_old_metric_and_Ernst_reading_on_the_same_orbit
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (z : SpaceTimeModel) (Z : c30rInsideSource H p z) (a : ℝ) :
    c30rOldData D Q p (z+a • eAxis 0)=c30rOldData D Q p z := by
  let r := c30rSourceRoom D p
  have P : r z∈H.outside := (D.product (_, _)).property
  have eq : r (z+a • eAxis 0)=H.flow.eval a (r z) := c30rSourceRoomFlow D p z a
  have d : c30rSourceMetric D p (z+a • eAxis 0)=c30rSourceMetric D p z :=
    c30rSourceMetricFlow D p z Z a
  change (c30rSourceMetric D p (z+a • eAxis 0),Q.a (r (z+a • eAxis 0)),
    Q.b (r (z+a • eAxis 0)),Q.ψ (r (z+a • eAxis 0)))=
    (c30rSourceMetric D p z,Q.a (r z),Q.b (r z),Q.ψ (r z))
  rw [d,eq,Q.aFlow (r z) P a,Q.bFlow (r z) P a,Q.twistFlow (r z) P a]

private theorem c30rTod2_original_time_repack_is_exactly_a_translate_of_its_unchanged_spatial_column
    (t : ℝ) (y : SpaceModel) :
    actualAxisRepack.symm (t,y)=actualAxisRepack.symm ((0:ℝ),y)+t • eAxis 0 := by
  apply actualAxisRepack.injective
  rw [ContinuousLinearEquiv.apply_symm_apply,actual_axisRepack_translate,
    ContinuousLinearEquiv.apply_symm_apply,zero_add]

/-- The original compact angle rooms and the final local limiting
equation can use one true open parameter/spatial tube, not a
parameter-relative fit or a supplied family of ambient frames.
Its stationary pullback has all actual time translates, including
on the same physical endpoint zero. -/
theorem c30rTod2_the_literal_original_sharp_metric_over_one_open_parameter_and_orbit_room_automatically_reads_all_true_times_with_full_Lorentz_and_jet_data
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (S : s∈Icc (0:ℝ) 1)
    (V : Set SpaceModel) (Vo : IsOpen V) (x : SpaceModel) (XV : x∈V)
    (X : c30rInsideSource H p (actualAxisRepack.symm (0,x)))
    (f : c30rOriginalF H (c30rSourceRoom D p (actualAxisRepack.symm (0,x)))<1) :
    let G := fun a=>c30rGSharpFromOriginal D Q p a
    ∃ U : Set (ℝ×SpaceModel),IsOpen U ∧ (s,x)∈U ∧ MapsTo Prod.snd U V ∧
      let O := (fun z : ℝ×SpaceTimeModel=>(z.1,(actualAxisRepack z.2).2)) ⁻¹' U
      O⊆c30rTod5ActualOpenRawSharpRoom D Q p ∧
      (∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) O) ∧
      (∀ z∈O,(G z.1 z.2).det<0 ∧ (G z.1 z.2).transpose=G z.1 z.2 ∧
        ∃ A : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
          ∀ a b,chartB (G z.1) z.2 a b=graphMinkowskiPair (A a) (A b)) ∧
      (∀ z∈U,∀ h : ℝ,G z.1 (actualAxisRepack.symm (0,z.2))=G z.1 (actualAxisRepack.symm (h,z.2))) := by
  intro G
  let K := c30rTod5ActualOpenRawSharpRoom D Q p
  let e := fun z : ℝ×SpaceModel=>(z.1,actualAxisRepack.symm (0,z.2))
  let U := (Prod.snd ⁻¹' V)∩e ⁻¹' K
  have ec : Continuous e := continuous_fst.prodMk
    (actualAxisRepack.symm.continuous.comp (continuous_const.prodMk continuous_snd))
  obtain ⟨Ko,GS,Lor⟩ := c30rTod5_the_original_open_sharp_parameter_room_is_one_full_native_Lorentz_chart_family D Q p
  have Uo : IsOpen U := (Vo.preimage continuous_snd).inter (Ko.preimage ec)
  have inU : (s,x)∈U := ⟨XV,
    c30rTod5_the_closed_actual_parameter_interval_lives_inside_one_genuinely_open_original_metric_room_where_expected
      D Q p (actualAxisRepack.symm (0,x)) X s S (Or.inr f)⟩
  let O := (fun z : ℝ×SpaceTimeModel=>(z.1,(actualAxisRepack z.2).2)) ⁻¹' U
  have OK : O⊆K := by
    intro z Z
    let y := (actualAxisRepack z.2).2
    let a := (actualAxisRepack z.2).1
    let z₀ := actualAxisRepack.symm ((0:ℝ),y)
    have inK : (z.1,z₀)∈K := Z.2
    have h : z.2=z₀+a • eAxis 0 := by
      calc
        _ = actualAxisRepack.symm (a,y) := (actualAxisRepack.symm_apply_apply z.2).symm
        _ = _ := c30rTod2_original_time_repack_is_exactly_a_translate_of_its_unchanged_spatial_column a y
    have Z₀ : c30rInsideSource H p z₀ := inK.1
    have raw := c30rTod2_stationary_four_columns_keep_each_old_metric_and_Ernst_reading_on_the_same_orbit D Q p z₀ Z₀ a
    change c30rInsideSource H p z.2 ∧ 1+z.1≠0 ∧
      0<c30rDataDen (z.1,c30rOldData D Q p z.2) ∧ 0<c30rDataRealD (z.1,c30rOldData D Q p z.2)
    rw [h,raw]
    exact ⟨by unfold c30rInsideSource at Z₀ ⊢; rwa [actual_axisRepack_translate],inK.2⟩
  refine ⟨U,Uo,inU,(fun z Z=>Z.1),OK,fun i j=>(GS i j).mono OK,?_,?_⟩
  · intro z Z
    obtain ⟨det,Sy,I,h⟩ := Lor z (OK Z)
    exact ⟨det,Sy,I,fun a b=>
      (c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator (G z.1) z.2 a b Sy).symm.trans (h a b)⟩
  · intro z Z t
    let z₀ := actualAxisRepack.symm ((0:ℝ),z.2)
    have inK : (z.1,z₀)∈K := Z.2
    have Z₀ : c30rInsideSource H p z₀ := inK.1
    rw [c30rTod2_original_time_repack_is_exactly_a_translate_of_its_unchanged_spatial_column t z.2]
    exact (c30rTrueSourceScalarFlow D Q p z₀ Z₀ t z.1).2.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_literal_original_sharp_metric_over_one_open_parameter_and_orbit_room_automatically_reads_all_true_times_with_full_Lorentz_and_jet_data
