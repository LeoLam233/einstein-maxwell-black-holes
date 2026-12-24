import integration_tod3.RestActualFoliationIntrinsicAcceleration
import integration_tod3.RestActualMetricProducedFoliationNormal
import integration_tod3.SpinActualPositiveOrthonormalFrame
import Mathlib.Tactic.NoncommRing

/-! Construct the adapted original foliation book from the actual
written metric, its genuine spacelike coordinate leaves and their
proved maximality. The unit normal, lapse and complete oriented
orthonormal frame are all produced, not separately postulated. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_spatial_lift_pair_only_true_spatial_block
    (G : Cov2) (z : SpaceTimeModel) (v w : SpaceModel) :
    chartB G z (restSpatialToSpaceTime v) (restSpatialToSpaceTime w)=
      endMatrixPair (restMassPhysicalSpatialBlock G z) v w := by
  have s0 (v' : SpaceModel) : restSpatialToSpaceTime v' 0=0 := rfl
  have sp (v' : SpaceModel) (i : Ix3) : restSpatialToSpaceTime v' i.succ=v' i := rfl
  have E (i : Ix4) :
      (∑ j : Ix4,G z i j*(restSpatialToSpaceTime v i*restSpatialToSpaceTime w j))=
        ∑ j : Ix3,G z i j.succ*(restSpatialToSpaceTime v i*w j) := by
    rw [Fin.sum_univ_succ]
    simp only [s0,sp,mul_zero,zero_add]
  rw [chartB_eval,Fin.sum_univ_succ,E 0]
  have K : (∑ i : Ix3,∑ j : Ix4,G z i.succ j*
      (restSpatialToSpaceTime v i.succ*restSpatialToSpaceTime w j))=
      ∑ i : Ix3,∑ j : Ix3,G z i.succ j.succ*(restSpatialToSpaceTime v i.succ*w j) :=
    Finset.sum_congr rfl (fun i _=>E i.succ)
  rw [K]
  simp only [s0,sp,zero_mul,mul_zero,Finset.sum_const_zero,zero_add]
  unfold endMatrixPair restMassPhysicalSpatialBlock
  simp only [Matrix.of_apply]
  exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))

theorem rest_mass_actual_spacelike_written_block_has_adapted_frame
    (G : Cov2) (z : SpaceTimeModel) (M : MetricConnectionAt G z)
    (L : (G z).det<0)
    (sym : (G z).transpose=G z)
    (pos : ∀ u : Ix3→ℝ,u≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G z) u) :
    0<(restMassPhysicalSpatialBlock G z).det ∧
    ∃ e : Ix4→SpaceTimeModel,e 0=restMassTrueGraphNormal G z ∧
      (∀ i : Ix3,e i.succ 0=0) ∧
      ∀ i j,chartB G z (e i) (e j)=normDFrame i j := by
  let h := restMassPhysicalSpatialBlock G z
  let B := actualSpinCoframe h
  let P := B⁻¹
  have hSym (i j : Ix3) : h i j=h j i :=
    congrArg (fun F : Matrix Ix4 Ix4 ℝ=>F j.succ i.succ) sym
  obtain ⟨Gram,hB⟩ := actual_spin_coframe_gram_positive h hSym pos
  have hD : 0<h.det := by
    rw [←Gram,Matrix.det_mul,Matrix.det_transpose]
    exact mul_pos hB hB
  have U : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.ne'
  have T : P.transpose*h*P=1 := by
    have BP : B*P=1 := Matrix.mul_nonsing_inv B U
    rw [←Gram]
    calc
      P.transpose*(B.transpose*B)*P=(B*P).transpose*(B*P) := by
        rw [Matrix.transpose_mul]
        simp only [mul_assoc]
      _=_ := by rw [BP,Matrix.transpose_one,one_mul]
  let n := restMassTrueGraphNormal G z
  let e : Ix4→SpaceTimeModel := Fin.cases n
    (fun i=>restSpatialToSpaceTime (WithLp.toLp 2 (fun j=>P j i)))
  have R := rest_mass_true_graph_normal_really_future_and_unit G z M L hD
  have W (v : SpaceModel) : chartB G z n (restSpatialToSpaceTime v)=0 := by
    have H := rest_mass_foliation_normal_covector_reads_time G (restMassTrueGraphNormal G)
      (restMassTrueGraphLapse G) z (restSpatialToSpaceTime v) R.2.2.2
    change chartB G z n (restSpatialToSpaceTime v)= -(restMassTrueGraphLapse G z)*0 at H
    exact H.trans (mul_zero _)
  have E (i j : Ix3) : chartB G z (e i.succ) (e j.succ)=(1:SpinRealMatrix) i j := by
    change chartB G z (restSpatialToSpaceTime (WithLp.toLp 2 (fun a=>P a i)))
      (restSpatialToSpaceTime (WithLp.toLp 2 (fun b=>P b j)))=_
    rw [rest_mass_actual_spatial_lift_pair_only_true_spatial_block]
    have A := congrArg (fun Q : SpinRealMatrix=>Q i j) T
    rw [←A]
    unfold endMatrixPair
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>by ring))
  refine ⟨hD,e,rfl,fun _=>rfl,?_⟩
  intro i j
  refine Fin.cases ?_ (fun a=>?_) i
  · refine Fin.cases ?_ (fun b=>?_) j
    · change chartB G z n n=normDFrame 0 0
      simpa [normDFrame,normFrameSign] using R.2.2.1
    · change chartB G z n (restSpatialToSpaceTime (WithLp.toLp 2 (fun a=>P a b)))=normDFrame 0 b.succ
      rw [W]
      unfold normDFrame
      exact (Matrix.diagonal_apply_ne normFrameSign (Fin.succ_ne_zero b).symm).symm
  · refine Fin.cases ?_ (fun b=>?_) j
    · change chartB G z (restSpatialToSpaceTime (WithLp.toLp 2 (fun i=>P i a))) n=normDFrame a.succ 0
      rw [M.symm,W]
      unfold normDFrame
      exact (Matrix.diagonal_apply_ne normFrameSign (Fin.succ_ne_zero a)).symm
    · rw [E]
      by_cases h : a=b
      · subst b
        simp [normDFrame,normFrameSign]
      · rw [Matrix.one_apply,ite_eq_right h]
        unfold normDFrame
        exact (Matrix.diagonal_apply_ne normFrameSign (fun q=>h (Fin.succ_inj.mp q))).symm

def restMassActualMaximalFoliationFromWrittenMetric
    (G : Cov2) (U : Set SpaceTimeModel) (Uo : IsOpen U)
    (Gsm : ∀ i j,ContDiffOn ℝ ∞ (fun y=>G y i j) U)
    (sym : ∀ y,(G y).transpose=G y) (lor : ∀ y∈U,(G y).det<0)
    (spacelike : ∀ y∈U,∀ u : Ix3→ℝ,u≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G y) u)
    (maximal : ∀ y∈U,chartVectorDivergence G (restMassTrueGraphNormal G) y=0) :
    RestActualOriginalMaximalFoliation U := by
  have M (y : SpaceTimeModel) (hy : y∈U) := actual_genericChartMetricConnectionAt G U Uo Gsm
    (fun z a b=>congrArg (fun B : Matrix Ix4 Ix4 ℝ=>B b a) (sym z))
    (fun z hz=>(lor z hz).ne) y hy
  have D (y : SpaceTimeModel) (hy : y∈U) :=
    rest_mass_actual_spacelike_written_block_has_adapted_frame G y (M y hy) (lor y hy)
      (sym y) (spacelike y hy)
  have reg := rest_mass_true_graph_lapse_and_normal_smooth G U Gsm lor (fun y hy=>(D y hy).1)
  have E (y : SpaceTimeModel) (hy : y∈U) :=
    rest_mass_true_graph_normal_really_future_and_unit G y (M y hy) (lor y hy) (D y hy).1
  exact {
    O := Uo
    metric := G
    normal := restMassTrueGraphNormal G
    lapse := restMassTrueGraphLapse G
    metricC := Gsm
    normalC := reg.2
    lapseC := reg.1
    sym := sym
    neg := lor
    lapsePos := fun y hy=>(E y hy).1
    unit := fun y hy=>(E y hy).2.2.1
    lower := fun y hy=>(E y hy).2.2.2
    actualAllLeavesMaximal := maximal
    adapted := fun y hy=>(D y hy).2 }

#print axioms rest_mass_actual_spatial_lift_pair_only_true_spatial_block
#print axioms rest_mass_actual_spacelike_written_block_has_adapted_frame
#print axioms restMassActualMaximalFoliationFromWrittenMetric
end
end EMClassification.Tod3.RestHarmonic
