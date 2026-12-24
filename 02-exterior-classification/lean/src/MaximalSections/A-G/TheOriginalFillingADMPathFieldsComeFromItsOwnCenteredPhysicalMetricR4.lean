import C30RTod5TheRealStaticBlockAndWrittenShiftPayTheSamePhysicalADMPairR2
import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_TWO_WAY_FILLED_PHYSICAL_PATHS_PAY_ONE_NORMALIZED_HEIGHT_BOUND_OVER_THE_ENTIRE_SHIFT_HOMOTOPY_R4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators Manifold
noncomputable section

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]

def c30rTod5ActualCenteredADMChartDerivative
    (A : ActualSpatialMetricAtlas B) (p : B) : SpaceModel→L[ℝ]SpaceModel :=
  mfderiv CutModel 𝓘(ℝ,SpaceModel) (A.chart p) p

def c30rTod5ActualCenteredADMNativeBlock
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A) (p : B) :
    Matrix Ix4 Ix4 ℝ :=
  D.metric p (A.chart p p)

def c30rTod5ActualCenteredADMNativeShift
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A) (p : B) : SpaceModel :=
  WithLp.toLp 2 (D.shift p (A.chart p p))

def c30rTod5ActualIntrinsicOldADMLapse
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A) (p : B) : ℝ :=
  Real.sqrt (-(c30rTod5ActualCenteredADMNativeBlock A D p) 0 0)

def c30rTod5ActualIntrinsicOldADMSpatialMetric
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A) :
    ActualFillingWrittenSpatialBlock B :=
  fun p=>(c30rTod5OriginalStaticSpatialMetric (c30rTod5ActualCenteredADMNativeBlock A D p)).bilinearComp
    (c30rTod5ActualCenteredADMChartDerivative A p) (c30rTod5ActualCenteredADMChartDerivative A p)

def c30rTod5ActualIntrinsicOldADMShift
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A) :
    (p : B)→ActualFillingWrittenVector p :=
  fun p=>mfderiv 𝓘(ℝ,SpaceModel) CutModel (A.chart p).symm (A.chart p p)
    (c30rTod5ActualCenteredADMNativeShift A D p)

theorem c30rTod5_actual_ADM_chart_inverse_returns_every_physical_spatial_velocity
    (A : ActualSpatialMetricAtlas B)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (p : B) :
    let e := A.chart p
    let y := e p
    let J := c30rTod5ActualCenteredADMChartDerivative A p
    let K := mfderiv 𝓘(ℝ,SpaceModel) CutModel e.symm y
    J.comp K=ContinuousLinearMap.id ℝ SpaceModel ∧ K.comp J=ContinuousLinearMap.id ℝ SpaceModel := by
  intro e y J K
  have PS : p∈e.source := A.memSource p
  have Y : y∈e.target := e.map_source PS
  have eD : MDifferentiableAt CutModel 𝓘(ℝ,SpaceModel) e p :=
    ((hq p).contMDiffAt (e.open_source.mem_nhds PS)).mdifferentiableAt (by simp)
  have dD : MDifferentiableAt 𝓘(ℝ,SpaceModel) CutModel e.symm y :=
    ((he p).contMDiffAt (e.open_target.mem_nhds Y)).mdifferentiableAt (by simp)
  have R : e∘e.symm=ᶠ[𝓝 y]id :=
    (e.open_target.eventually_mem Y).mono (fun y Y=>e.right_inv Y)
  have L : e.symm∘e=ᶠ[𝓝 p]id :=
    (e.open_source.eventually_mem PS).mono (fun y Y=>e.left_inv Y)
  have P : e.symm y=p := e.left_inv PS
  have E : MDifferentiableAt CutModel 𝓘(ℝ,SpaceModel) e (e.symm y) := P.symm ▸ eD
  constructor
  · have h := R.mfderiv_eq (I:=𝓘(ℝ,SpaceModel)) (I':=𝓘(ℝ,SpaceModel))
    rw [mfderiv_comp y E dD,mfderiv_id,P] at h
    exact h
  · let g : B→SpaceModel := e
    let k : SpaceModel→B := e.symm
    have kg : MDifferentiableAt 𝓘(ℝ,SpaceModel) CutModel k (g p) := dD
    have gg : MDifferentiableAt CutModel 𝓘(ℝ,SpaceModel) g p := eD
    have comp : mfderiv CutModel CutModel (k∘g) p=K.comp J :=
      mfderiv_comp p kg gg
    have h := L.mfderiv_eq (I:=CutModel) (I':=CutModel)
    rw [mfderiv_id] at h
    rw [←comp]
    ext v
    change (mfderiv CutModel CutModel (k∘g) p) v=v
    exact DFunLike.congr_fun h v

private theorem c30rTod5_native_ADM_metric_at_zero_is_its_own_literal_static_block
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (p : B) (y : SpaceModel) :
    D.metricAt 0 p (actualFillingNativeADMRead p y)=D.metric p y := by
  rw [actualFilling_native_ADM_metric_reads_same_spatial_slot]
  have Z : rankTerm (fun _ : Ix4=>(0:ℝ)) actualFillingADMTimeCovector=0 := by
    ext i j
    simp only [rankTerm_slot,zero_mul,Matrix.zero_apply]
  simp only [actualFillingADMShiftMatrix,actualRankMetric,actualRankA,zero_mul,one_smul,div_one,Z,
    add_zero,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]

/-- The global scalar lapse, tangent-space spatial metric and true
shift used by every filled causal path are determined by the VERY
same original filled tensor. Reading a tangent in its own physical
chart sends this intrinsic pair to the exact native four-column
matrix used by the filled maximal equation. -/
theorem c30rTod5_the_same_true_filling_produces_its_actual_intrinsic_ADM_path_fields_and_exact_graph_pair
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (Lor : ∀ p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt 0 p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b))
    (time : ∀ p y,y∈(A.chart p).target→((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
    (cross : ∀ p y,y∈(A.chart p).target→∀ i : Ix3,
      ((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) i.succ 0=0) :
    let a := c30rTod5ActualIntrinsicOldADMLapse A D
    let h := c30rTod5ActualIntrinsicOldADMSpatialMetric A D
    let Z := c30rTod5ActualIntrinsicOldADMShift A D
    (∀ p,0<a p) ∧ (∀ p v,v≠0→0<h p v v) ∧
      ∀ p (r : ℝ) (U W : ℝ×SpaceModel),
        let J := c30rTod5ActualCenteredADMChartDerivative A p
        let z := actualFillingNativeADMRead p (A.chart p p)
        filledADMShiftPair (a p) (h p) (Z p) r U W=
          chartB (D.metricAt r p) z
            (actualAxisRepack.symm (U.1,J U.2)) (actualAxisRepack.symm (W.1,J W.2)) := by
  intro a h Z
  have point (p : B) :
      let y := A.chart p p
      let H := c30rTod5ActualCenteredADMNativeBlock A D p
      let q := actualFillingNativeADMRead p y
      H=D.metricAt 0 p q ∧ IsUnit H.det ∧ H.transpose=H ∧ (H⁻¹) 0 0<0 ∧
        ∀ i : Ix3,(H⁻¹) i.succ 0=0 := by
    intro y H q
    have Y : y∈(A.chart p).target := (A.chart p).map_source (A.memSource p)
    have E : H=D.metricAt 0 p q := (c30rTod5_native_ADM_metric_at_zero_is_its_own_literal_static_block A D p y).symm
    have F : H.det<0 := D.negative p y Y
    have S : H.transpose=H := D.symmetric p y Y
    exact ⟨E,isUnit_iff_ne_zero.mpr F.ne,S,E.symm ▸ time p y Y,E.symm ▸ cross p y Y⟩
  refine ⟨?_,?_,?_⟩
  · intro p
    obtain ⟨_,D₀,S,T,P⟩ := point p
    exact Real.sqrt_pos.mpr (neg_pos.mpr
      (c30rTod5_the_same_static_inverse_column_pays_its_covariant_time_and_zero_cross_slots _ D₀ S T P).1)
  · intro p v V
    let y := A.chart p p
    let H := c30rTod5ActualCenteredADMNativeBlock A D p
    let J := c30rTod5ActualCenteredADMChartDerivative A p
    let q := actualFillingNativeADMRead p y
    obtain ⟨E,D₀,S,T,_⟩ := point p
    have Y : y∈(A.chart p).target := (A.chart p).map_source (A.memSource p)
    obtain ⟨F,Fread⟩ := Lor p y Y
    let K : SpaceModel→L[ℝ]SpaceModel := mfderiv 𝓘(ℝ,SpaceModel) CutModel (A.chart p).symm y
    have Jv : J v≠0 := by
      intro k
      have eq : K.comp J=ContinuousLinearMap.id ℝ SpaceModel :=
        (c30rTod5_actual_ADM_chart_inverse_returns_every_physical_spatial_velocity A he hq p).2
      have z : K (J v)=v := congrArg (fun L : SpaceModel→L[ℝ]SpaceModel=>L v) eq
      rw [k,map_zero] at z
      exact V z.symm
    have Hframe (u v : SpaceTimeModel) : actualFillingPair4 H u v=graphMinkowskiPair (F u) (F v) := by
      rw [show H=D.metricAt 0 p q from E]
      exact Fread u v
    have Hp := actualFilling_adapted_spatial_positive_from_same_Lorentz_conormal H D₀ (neg_pos.mpr T)
      F F.injective F.map_zero Hframe (J v) Jv
    let v' := c30rTod5OriginalPhysicalSpatialLift (J v)
    have V0 : v' 0=0 := (c30rLead14_actualAxisRepack_symm_reads_all_slots ((0:ℝ),J v)).1
    have V1 (i : Ix3) : v' i.succ=J v i := (c30rLead14_actualAxisRepack_symm_reads_all_slots ((0:ℝ),J v)).2 i
    have S : chartB (fun _=>H) 0 v' v' =
        ∑ i : Ix3,∑ j : Ix3,actualFillingAdaptedSpatialMetric H i j*J v j*J v i := by
      rw [chartB_eval,Fin.sum_univ_succ]
      have Z₀ : (∑ j : Ix4,H 0 j*(v' 0*v' j))=0 := by
        simp only [V0,zero_mul,mul_zero,Finset.sum_const_zero]
      rw [Z₀,zero_add]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_succ]
      simp only [V0,mul_zero,add_zero,zero_add,V1]
      apply Finset.sum_congr rfl
      intro j _
      change H i.succ j.succ*(J v i*J v j)=H i.succ j.succ*J v j*J v i
      ring
    change 0<chartB (fun _=>H) 0 v' v'
    rw [S]
    exact Hp
  · intro p r U W J q
    let H := c30rTod5ActualCenteredADMNativeBlock A D p
    let z := c30rTod5ActualCenteredADMNativeShift A D p
    obtain ⟨_,D₀,S,T,P⟩ := point p
    have Z' : J (Z p)=z := by
      have eq := (c30rTod5_actual_ADM_chart_inverse_returns_every_physical_spatial_velocity A he hq p).1
      exact congrArg (fun L : SpaceModel→L[ℝ]SpaceModel=>L z) eq
    have mat : D.metricAt r p q=actualFillingADMShiftMatrix H (fun i=>z i) r :=
      actualFilling_native_ADM_metric_reads_same_spatial_slot D r p (A.chart p p)
    have eq := (c30rTod5_the_original_native_static_block_and_same_shift_read_the_real_ADM_split_on_every_pair
      H D₀ S T P z r (U.1,J U.2) (W.1,J W.2)).2
    have eU : J (U.2+(r*U.1) • Z p)=J U.2+(r*U.1) • z := by rw [map_add,map_smul,Z']
    have eW : J (W.2+(r*W.1) • Z p)=J W.2+(r*W.1) • z := by rw [map_add,map_smul,Z']
    change -(a p^2*U.1*W.1)+c30rTod5OriginalStaticSpatialMetric H
      (J (U.2+(r*U.1) • Z p)) (J (W.2+(r*W.1) • Z p))=_
    rw [eU,eW]
    calc
      _ = filledADMShiftPair (Real.sqrt (-H 0 0)) (c30rTod5OriginalStaticSpatialMetric H) z
            r (U.1,J U.2) (W.1,J W.2) := rfl
      _ = chartB (fun _=>actualFillingADMShiftMatrix H (fun i=>z i) r) 0
            (actualAxisRepack.symm (U.1,J U.2)) (actualAxisRepack.symm (W.1,J W.2)) := eq.symm
      _ = _ := by simp only [chartB_eval,mat]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_true_filling_produces_its_actual_intrinsic_ADM_path_fields_and_exact_graph_pair
