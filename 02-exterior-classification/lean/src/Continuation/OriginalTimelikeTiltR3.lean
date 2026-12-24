import C30RLead14ActualPressureRoomR3
import TOD6_AFFINE_WRITTEN_ISOMETRY

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The true stationary time determines a timelike coordinate column
with time component one. It can be chosen without assuming that the
stationary Killing column itself is timelike on this graph. -/
theorem c30rLead14_original_temporal_clock_gives_an_actual_timelike_tilt
    (G : Cov2) (x : SpaceTimeModel) (D : IsUnit (G x).det)
    (time : (G x)⁻¹ 0 0 < 0) :
    ∃ v : SpaceModel,
      chartB G x (actualAxisRepack.symm (1,v)) (actualAxisRepack.symm (1,v)) =
        ((G x)⁻¹ 0 0)⁻¹ ∧
      chartB G x (actualAxisRepack.symm (1,v)) (actualAxisRepack.symm (1,v)) < 0 := by
  let M := G x
  let Q := M⁻¹
  let a := Q 0 0
  let u : SpaceTimeModel := WithLp.toLp 2 (fun i=>Q i 0/a)
  have a0 : a<0 := time
  have u0 : u 0=1 := div_self a0.ne
  let v := (actualAxisRepack u).2
  have uv : actualAxisRepack.symm (1,v)=u := by
    apply actualAxisRepack.injective
    rw [actualAxisRepack.apply_symm_apply]
    exact Prod.ext u0.symm rfl
  have row (i : Ix4) : M.mulVec (fun j=>u j) i=(1:Matrix Ix4 Ix4 ℝ) i 0/a := by
    change (∑ j : Ix4,M i j*(Q j 0/a))=(1:Matrix Ix4 Ix4 ℝ) i 0/a
    simp_rw [←mul_div_assoc,←Finset.sum_div]
    change (M*Q) i 0/a=(1:Matrix Ix4 Ix4 ℝ) i 0/a
    rw [Matrix.mul_nonsing_inv _ D]
  have B : chartB G x u u=a⁻¹ := by
    rw [chartB_eval]
    have R (i : Ix4) : (∑ j : Ix4,M i j*(u i*u j))=u i*((1:Matrix Ix4 Ix4 ℝ) i 0/a) := by
      rw [←row]
      change (∑ j : Ix4,M i j*(u i*u j))=u i*(∑ j : Ix4,M i j*u j)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    change (∑ i : Ix4,∑ j : Ix4,M i j*(u i*u j))=a⁻¹
    simp_rw [R]
    simp [Matrix.one_apply,ite_div,mul_ite,u0,one_div]
  refine ⟨v,?_,?_⟩
  · simpa only [uv] using B
  · rw [uv,B]
    exact inv_lt_zero.mpr a0

/-- The centered affine change from a nonstationary tilted graph to
the original stationary coordinates. -/
def c30rLead14TiltLinear (v : SpaceModel) : (ℝ×SpaceModel)≃ₗ[ℝ](ℝ×SpaceModel) where
  toFun q := (q.1,q.2+q.1 • v)
  invFun q := (q.1,q.2-q.1 • v)
  left_inv q := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv q := Prod.ext rfl (sub_add_cancel _ _)
  map_add' q r := by
    apply Prod.ext
    · rfl
    · change (q.2+r.2)+(q.1+r.1) • v=(q.2+q.1 • v)+(r.2+r.1 • v)
      rw [add_smul]
      abel
  map_smul' s q := by
    apply Prod.ext
    · rfl
    · change s • q.2+(s*q.1) • v=s • (q.2+q.1 • v)
      rw [smul_add,smul_smul]

def c30rLead14TiltWritten (v : SpaceModel) : SpaceTimeModel≃L[ℝ]SpaceTimeModel :=
  actualAxisRepack.trans ((c30rLead14TiltLinear v).toContinuousLinearEquiv.trans actualAxisRepack.symm)

theorem c30rLead14_written_tilt_pays_its_exact_old_time_and_space_columns
    (v : SpaceModel) (q : SpaceTimeModel) :
    actualAxisRepack (c30rLead14TiltWritten v q) =
      ((actualAxisRepack q).1,actualGraphAffineTiltedOldSpatialRead v (actualAxisRepack q)) := by
  change actualAxisRepack (actualAxisRepack.symm _) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem c30rLead14_written_tilt_tall_axis_is_the_timelike_old_column
    (v : SpaceModel) : c30rLead14TiltWritten v (eAxis 0)=actualAxisRepack.symm (1,v) := by
  apply actualAxisRepack.injective
  rw [c30rLead14_written_tilt_pays_its_exact_old_time_and_space_columns,
    actualAxisRepack.apply_symm_apply,actual_axisRepack_axis0]
  change ((1:ℝ),0+(1:ℝ) • v)=(1,v)
  simp

theorem c30rLead14_written_tilt_keeps_the_actual_original_Killing_column
    (v : SpaceModel) :
    c30rLead14TiltWritten v (actualGraphAffineTiltedKillingColumn v)=eAxis 0 := by
  apply actualAxisRepack.injective
  rw [c30rLead14_written_tilt_pays_its_exact_old_time_and_space_columns,
    actual_axisRepack_axis0]
  unfold actualGraphAffineTiltedKillingColumn
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change ((1:ℝ),-v+(1:ℝ) • v)=(1,0)
  simp

set_option maxHeartbeats 0 in
/-- Center the original smooth metric family at its actual stationary
event, choose its genuine timelike tilted vertical and retain one open
room for the nearby original metric parameters. Its old Killing
direction is the fixed affine (1,-v), while the tall graph axis is
timelike throughout the selected neighborhood. -/
theorem c30rLead14_one_original_temporal_metric_family_pays_its_fixed_tilted_chart
    (G : ℝ → Cov2) (U : Set (ℝ×SpaceTimeModel)) (UO : IsOpen U) (s : ℝ) (b : SpaceTimeModel)
    (C : ∀ i j,ContDiffOn ℝ ∞ (fun q : ℝ×SpaceTimeModel=>G q.1 q.2 i j) U)
    (N : ∀ q∈U,(G q.1 q.2).det<0)
    (S : ∀ s z i j,G s z i j=G s z j i)
    (X : (s,b)∈U) (time : (G s b)⁻¹ 0 0<0) :
    ∃ (v : SpaceModel) (V : Set (ℝ×SpaceTimeModel)),IsOpen V∧(s,0)∈V∧
      let A := c30rLead14TiltWritten v
      let G' := fun q=>nullFluxBoxMetric (G q) b A
      MapsTo (fun q=>(q.1,b+A q.2)) V U∧
      (∀ i j,ContDiffOn ℝ ∞ (fun p : ℝ×SpaceTimeModel=>G' p.1 p.2 i j) V)∧
      (∀ p∈V,(G' p.1 p.2).det<0)∧(∀ q z,(G' q z).transpose=G' q z)∧
      ∀ p∈V,chartB (G' p.1) p.2 (eAxis 0) (eAxis 0)<0 := by
  obtain ⟨v,_,Vtime⟩ := c30rLead14_original_temporal_clock_gives_an_actual_timelike_tilt
    (G s) b (isUnit_iff_ne_zero.mpr (N _ X).ne) time
  let A := c30rLead14TiltWritten v
  let f (q : ℝ×SpaceTimeModel) := (q.1,b+A q.2)
  let H := f⁻¹' U
  let G' := fun q=>nullFluxBoxMetric (G q) b A
  have fC : ContDiff ℝ ∞ f := contDiff_fst.prodMk (contDiff_const.add (A.contDiff.comp contDiff_snd))
  have Ho : IsOpen H := UO.preimage fC.continuous
  have HC : (s,(0:SpaceTimeModel))∈H := by
    change (s,b+A 0)∈U
    rwa [map_zero,add_zero]
  let B := fluxTransferMatrix A.toContinuousLinearMap
  have gS (i j : Ix4) : ContDiffOn ℝ ∞ (fun p : ℝ×SpaceTimeModel=>G' p.1 p.2 i j) H := by
    change ContDiffOn ℝ ∞ (fun p : ℝ×SpaceTimeModel=>(B.transpose*G p.1 (b+A p.2)*B) i j) H
    simp only [Matrix.mul_apply]
    exact actualGraph_smooth_sum_of_native_coefficients_on_exact_room H Finset.univ
      (fun k p => (∑ a : Ix4,B.transpose i a*G p.1 (b+A p.2) a k)*B k j)
      (fun k _ =>
        (actualGraph_smooth_sum_of_native_coefficients_on_exact_room H Finset.univ
          (fun a p => B.transpose i a*G p.1 (b+A p.2) a k)
          (fun a _ => contDiffOn_const.mul ((C a k).comp fC.contDiffOn (fun _ M=>M)))).mul
        contDiffOn_const)
  let T (p : ℝ×SpaceTimeModel) := chartB (G' p.1) p.2 (eAxis 0) (eAxis 0)
  have tc : ContinuousOn T H := by
    have B0 (p : ℝ×SpaceTimeModel) :
        T p=G' p.1 p.2 0 0 := chartB_axes (G' p.1) p.2 0 0
    exact (gS 0 0).continuousOn.congr (fun p _=>B0 p)
  have t0 : T (s,0)<0 := by
    dsimp only [T,G']
    rw [nullFluxBoxMetric_bilinear,map_zero,add_zero,
      c30rLead14_written_tilt_tall_axis_is_the_timelike_old_column]
    exact Vtime
  let V := H∩T⁻¹' Iio (0:ℝ)
  refine ⟨v,V,tc.isOpen_inter_preimage Ho isOpen_Iio,⟨HC,t0⟩,fun _ H=>H.1,
    fun i j=>(gS i j).mono inter_subset_left,?_,?_,fun p Hp=>Hp.2⟩
  · exact fun p Hp=>nullArea_affineMetric_det_negative (G p.1) b p.2 A (N _ Hp.1)
  · intro q z
    ext i j
    exact nullArea_affineMetric_symm (G q) b A (S q) z j i

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_original_temporal_clock_gives_an_actual_timelike_tilt
#print axioms EMClassification.Tod4.c30rLead14_written_tilt_keeps_the_actual_original_Killing_column
#print axioms EMClassification.Tod4.c30rLead14_one_original_temporal_metric_family_pays_its_fixed_tilted_chart
