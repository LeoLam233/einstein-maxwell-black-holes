import C30RTod5OnePhysicalFutureColumnOrientsTheWholeTrueSharpGraphWithoutTemporalStationaryTimeR3
import TOD4_TOD5_GRAPH_ACTUAL_THE_ORIGINAL_FILLED_STATIONARY_METRIC_ITSELF_PRODUCES_ITS_TRUE_STATIC_BASE_SHIFT_AND_EXACT_ADM_HOMOTOPY_R4
import C30RTod5OneFixedActualSharpComparisonGraphPaysTheEntireCompactTiltReserveR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.SpinClifford Tod3.ChartCovariance Tod3.SwitchedFlux Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B]

def c30rTod5ActualUnitTimeSpatialColumn (G : Matrix Ix4 Ix4 ℝ) : SpaceModel :=
  WithLp.toLp 2 (fun i=>G⁻¹ i.succ 0/G⁻¹ 0 0)

theorem c30rTod5_actual_unit_time_column_pairs_as_the_original_clock_not_as_the_Killing_vector
    (G : Cov2) (z : SpaceTimeModel)
    (D : IsUnit (G z).det) (T : ((G z)⁻¹) 0 0≠0) :
    let W := actualAxisRepack.symm ((1:ℝ),c30rTod5ActualUnitTimeSpatialColumn (G z))
    ∀ a,chartB G z a W=a 0/((G z)⁻¹) 0 0 := by
  intro W a
  let q := ((G z)⁻¹) 0 0
  obtain ⟨W₀,Ws⟩ := c30rLead14_actualAxisRepack_symm_reads_all_slots
    ((1:ℝ),c30rTod5ActualUnitTimeSpatialColumn (G z))
  have reads (i : Ix4) : W i=(G z)⁻¹ i 0/q := by
    refine Fin.cases ?_ (fun j=>?_) i
    · change W 0=q/q
      rw [W₀,div_self T]
    · exact Ws j
  have raised (i : Ix4) : ∑ j : Ix4,G z i j*W j=(1 : Matrix Ix4 Ix4 ℝ) i 0/q := by
    simp only [reads,←mul_div_assoc,←Finset.sum_div,←Matrix.mul_apply,Matrix.mul_nonsing_inv _ D]
  rw [chartB_eval]
  have e (i : Ix4) : ∑ j : Ix4,G z i j*(a i*W j)=
      a i*((1 : Matrix Ix4 Ix4 ℝ) i 0/q) := by
    rw [←raised,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [e,Matrix.one_apply]
  rw [Fin.sum_univ_succ]
  simp [q,div_eq_mul_inv,Fin.succ_ne_zero]

private theorem c30rTod5_the_actual_unit_time_column_is_a_native_spatial_vector
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (p q x : B) (X : x∈(A.chart p).source∩(A.chart q).source) :
    let L := fderiv ℝ (A.transition p q) (A.chart p x)
    L (c30rTod5ActualUnitTimeSpatialColumn (F.G s p (A.chart p x)))=
      c30rTod5ActualUnitTimeSpatialColumn (F.G s q (A.chart q x)) := by
  intro K
  let g := F.G s p (A.chart p x)
  let h := F.G s q (A.chart q x)
  let J := actualSpatialTransferMatrix K
  let W := c30rTod5ActualUnitTimeSpatialColumn g
  have g₀ : g.det≠0 := (F.negative s p _ ((A.chart p).map_source X.1)).ne
  have h₀ : h.det≠0 := (F.negative s q _ ((A.chart q).map_source X.2)).ne
  obtain ⟨_,O⟩ := actualFilling_original_stationary_inverse_time_column_gives_its_same_spatial_shift_on_overlaps
    J g h g₀ h₀ (F.sameMetric s p q x X)
  have W' (i : Ix3) : W i= -actualFillingReadOriginalADMShift g i := by
    change g⁻¹ i.succ 0/g⁻¹ 0 0= -(-g⁻¹ i.succ 0/g⁻¹ 0 0)
    ring
  apply PiLp.ext
  intro i
  rw [←congrFun (actual_spatial_transfer_vector K W) i]
  change (∑ j : Ix3,J i j*W j)=h⁻¹ i.succ 0/h⁻¹ 0 0
  simp only [W',mul_neg,Finset.sum_neg_distrib]
  change -(J.mulVec (actualFillingReadOriginalADMShift g) i)=_
  rw [O]
  unfold actualFillingReadOriginalADMShift
  ring

private theorem c30rTod5_the_actual_unit_time_column_is_continuous_where_the_clock_is_temporal
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (p : B) (V : Set SpaceModel) (VT : V⊆(A.chart p).target)
    (Q : ∀ y∈V,((F.G s p y)⁻¹) 0 0<0) :
    ContinuousOn (fun y=>c30rTod5ActualUnitTimeSpatialColumn (F.G s p y)) V := by
  have C (i j : Ix4) : ContinuousOn (fun y=>((F.G s p y)⁻¹) i j) V :=
    (actualMatrix_inverse_coefficient_contDiffOn V (F.G s p)
      (fun i j=>(F.smooth s p i j).mono VT)
      (fun y Y=>(F.negative s p y (VT Y)).ne) i j).continuousOn
  let q (i : Ix3) (y : SpaceModel) := ((F.G s p y)⁻¹) i.succ 0/((F.G s p y)⁻¹) 0 0
  have dc (i : Ix3) : ContinuousOn (q i) V := (C i.succ 0).div (C 0 0) (fun y Y=>(Q y Y).ne)
  have each (i : Ix3) : ContinuousOn (fun y : SpaceModel=>q i y • endUnitAxis i) V :=
    (dc i).smul (continuousOn_const : ContinuousOn (fun _ : SpaceModel=>endUnitAxis i) V)
  have total : ContinuousOn (fun y : SpaceModel=>∑ i : Ix3,q i y • endUnitAxis i) V :=
    continuousOn_finset_sum Finset.univ (fun i _=>each i)
  refine total.congr ?_
  intro y _
  exact (sum_smul_endUnitAxis (c30rTod5ActualUnitTimeSpatialColumn (F.G s p y))).symm

/-- The retained old temporal normal is carried as a time-one vector
through the actual sharp core cone. The temporal normal of a joined
band is read from the true switched tensor. On their real overlap
the second vector pairs negatively with every first vector of time
one, so their convex blend stays in one physical time component.
At no point is the sharp core's affine time required to be temporal. -/
theorem c30rTod5_the_actual_old_normal_and_same_joined_temporal_normal_give_one_global_physical_time_column
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (V : Set B) (Vo : IsOpen V) (χ : B→ℝ) (χc : Continuous χ)
    (bounded : ∀ x,χ x∈Icc (0:ℝ) 1)
    (cut : ∀ x,x∉V→∀ᶠ q in 𝓝 x,χ q=0)
    (orth : ∀ p y,y∈(A.chart p).target→((F.G 1 p y)⁻¹) 0 0<0)
    (cap : ∀ p y,y∈(A.chart p).target→(A.chart p).symm y∈V→((F.G s p y)⁻¹) 0 0<0)
    (core : ∀ p y,y∈(A.chart p).target→χ ((A.chart p).symm y)<1→
      let G := (F.nativeSharp s).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let W := actualAxisRepack.symm ((1:ℝ),c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y))
      chartB G z W W<0) :
    ∃ C : C30RTod5PhysicalFutureAffineColumn A F s,∀ p y,
      C.v p y=
        (1-χ ((A.chart p).symm y)) • c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y) +
        χ ((A.chart p).symm y) • c30rTod5ActualUnitTimeSpatialColumn (F.G s p y) := by
  let g₀ (p : B) (y : SpaceModel) := c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y)
  let g₁ (p : B) (y : SpaceModel) := c30rTod5ActualUnitTimeSpatialColumn (F.G s p y)
  let v (p : B) (y : SpaceModel) :=
    (1-χ ((A.chart p).symm y)) • g₀ p y + χ ((A.chart p).symm y) • g₁ p y
  refine ⟨{ v := v,regular := ?_,actualChange := ?_,actualTimelike := ?_ },fun _ _=>rfl⟩
  · intro p y Y
    let e := A.chart p
    let x := e.symm y
    have X : x∈e.source := e.map_target Y
    have c0 : ContinuousAt (g₀ p) y :=
      (c30rTod5_the_actual_unit_time_column_is_continuous_where_the_clock_is_temporal A F 1 p e.target subset_rfl (orth p)).continuousAt
        (e.open_target.mem_nhds Y)
    have sc : ContinuousAt e.symm y := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds Y)
    by_cases hX : x∈V
    · let P := e.target∩e.symm ⁻¹' V
      have Po : IsOpen P := e.continuousOn_symm.isOpen_inter_preimage e.open_target Vo
      have D : y∈P := ⟨Y,hX⟩
      have c1 : ContinuousAt (g₁ p) y :=
        (c30rTod5_the_actual_unit_time_column_is_continuous_where_the_clock_is_temporal A F s p P inter_subset_left
          (fun y B=>cap p y B.1 B.2)).continuousAt (Po.mem_nhds D)
      have qC := χc.continuousAt.comp sc
      exact (((continuousAt_const.sub qC).smul c0).add (qC.smul c1)).continuousWithinAt
    · have H : v p=ᶠ[𝓝 y] g₀ p := by
        filter_upwards [sc.tendsto.eventually (cut x hX)] with y X
        have X' : χ ((A.chart p).symm y)=0 := X
        simp only [v,X',sub_zero,one_smul,zero_smul,add_zero]
      exact (c0.congr_of_eventuallyEq H).continuousWithinAt
  · intro p q x X
    let K := fderiv ℝ (A.transition p q) (A.chart p x)
    have h₀ : K (g₀ p (A.chart p x))=g₀ q (A.chart q x) :=
      c30rTod5_the_actual_unit_time_column_is_a_native_spatial_vector A F 1 p q x X
    have h₁ : K (g₁ p (A.chart p x))=g₁ q (A.chart q x) :=
      c30rTod5_the_actual_unit_time_column_is_a_native_spatial_vector A F s p q x X
    change K (v p (A.chart p x))=v q (A.chart q x)
    unfold v
    rw [(A.chart p).left_inv X.1,(A.chart q).left_inv X.2,map_add,map_smul,map_smul,h₀,h₁]
  · intro p y Y G z W
    let h := χ ((A.chart p).symm y)
    let U := actualAxisRepack.symm ((1:ℝ),g₀ p y)
    let W' := actualAxisRepack.symm ((1:ℝ),g₁ p y)
    have H : W=(1-h) • U+h • W' := by
      apply actualAxisRepack.injective
      simp only [W,U,W',map_add,map_smul,ContinuousLinearEquiv.apply_symm_apply]
      apply Prod.ext
      · change (1:ℝ)=(1-h)*1+h*1
        ring
      · rfl
    have h01 := bounded ((A.chart p).symm y)
    by_cases hd : h=0
    · rw [H,hd,sub_zero,one_smul,zero_smul,add_zero]
      exact core p y Y (by change h<1; rw [hd]; norm_num)
    have inside : (A.chart p).symm y∈V := by
      by_contra hn
      have C : χ ((A.chart p).symm y)=0 := (cut ((A.chart p).symm y) hn).self_of_nhds
      exact hd C
    have gread : G z=F.G s p y := F.nativeSharpReadsAllOriginalMetricSlots s 0 p y
    have q : ((G z)⁻¹) 0 0<0 := by rw [gread]; exact cap p y Y inside
    have d : IsUnit (G z).det := by rw [gread]; exact isUnit_iff_ne_zero.mpr (F.negative s p y Y).ne
    have vcap : ∀ a,chartB G z a W'=a 0/((G z)⁻¹) 0 0 := by
      have E := c30rTod5_actual_unit_time_column_pairs_as_the_original_clock_not_as_the_Killing_vector G z d q.ne
      intro a
      have col : W'=actualAxisRepack.symm ((1:ℝ),c30rTod5ActualUnitTimeSpatialColumn (G z)) :=
        congrArg (fun g : Matrix Ix4 Ix4 ℝ=>actualAxisRepack.symm ((1:ℝ),c30rTod5ActualUnitTimeSpatialColumn g)) gread.symm
      exact (congrArg (fun u : SpaceTimeModel=>chartB G z a u) col).trans (E a)
    have up : U 0=1 := (c30rLead14_actualAxisRepack_symm_reads_all_slots (1,g₀ p y)).1
    have wp : W' 0=1 := (c30rLead14_actualAxisRepack_symm_reads_all_slots (1,g₁ p y)).1
    have qq : chartB G z W' W'<0 := by rw [vcap,wp]; exact div_neg_of_pos_of_neg zero_lt_one q
    by_cases ht : h=1
    · simpa only [H,ht,sub_self,zero_smul,one_smul,zero_add] using qq
    have h0 : 0<h := lt_of_le_of_ne h01.1 (fun hz=>hd hz.symm)
    have h1 : h<1 := lt_of_le_of_ne h01.2 ht
    have uq : chartB G z U U<0 := core p y Y h1
    have cross : chartB G z U W'<0 := by rw [vcap,up]; exact div_neg_of_pos_of_neg zero_lt_one q
    have sym : chartB G z W' U=chartB G z U W' :=
      c30rLead14_written_symm_of_same_matrix G z W' U
        (fun i j=>by
          have gS := F.symmetric s p y Y
          rw [gread]
          exact (congrArg (fun X : Matrix Ix4 Ix4 ℝ=>X i j) gS).symm)
    have formula : chartB G z W W=
        (1-h)^2*chartB G z U U+2*(1-h)*h*chartB G z U W'+h^2*chartB G z W' W' := by
      rw [H]
      simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,sym]
      ring
    rw [formula]
    have A : (1-h)^2*chartB G z U U≤0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) uq.le
    have B : 2*(1-h)*h*chartB G z U W'≤0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h1.le)) h0.le) cross.le
    have D := mul_neg_of_pos_of_neg (sq_pos_of_pos h0) qq
    linarith only [A,B,D]

#print axioms c30rTod5_the_actual_old_normal_and_same_joined_temporal_normal_give_one_global_physical_time_column
end
end EMClassification.Tod4
