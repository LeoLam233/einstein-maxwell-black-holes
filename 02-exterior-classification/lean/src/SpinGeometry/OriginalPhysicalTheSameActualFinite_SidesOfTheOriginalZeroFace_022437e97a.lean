import C30RSeatSpin.OriginalPhysicalTheSameSignedFiniteGraphHasItsOwnSmoothClockFreeUnitNormalFromItsOriginalRegularTimelikeAxis
import C30RSeatSpin.OriginalPhysicalTheSameActualOddFiniteGraphPaysItsZeroSwitchAndExactErnstAdjustedShiftAtTheOriginalFaceR3
import C30RSeatSpin.OriginalPhysicalTheSameSignedFiniteSwitchUsesOnlyItsThreeTrueTangentsInTheSameOriginalFourFieldEnvironmentR2
import _native_ldh_flux_15.C30RSeatFluxCompatFaceRaise

/-! The inward switch is part of the same physical finite graph.
Its signed clock-free unit normal is produced by the original regular
axis and the same three-column Gram, while the original positive
sharp normal fixes its time sign. The true zero face has the genuine
angular stationary column, giving zero lapse and switch without any
stationary clock extending to the missing original event. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Tod4 SpinClifford SpinEnd RestHarmonic Recovery ChartCovariance PairedGeometry
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6800
set_option maxHeartbeats 10000000

theorem the_same_original_signed_finite_graph_pays_the_true_positive_switch_and_its_zero_trace_from_its_own_regular_axis_without_a_given_normal_or_a_virtual_Killing_clock
    (O P : Set SpaceModel) (oo : IsOpen O) (sub : P⊆O) (pc : IsPreconnected P)
    (x : SpaceModel) (xo : x∈O) (xc : x∈closure P) (xz : x 0=0)
    (B : SpaceModel→ChartBilinear) (T K ν : SpaceModel→SpaceTimeModel)
    (dt : SpaceModel→SpaceTimeModel→L[ℝ]ℝ)
    (J : SpaceModel→SpaceModel→L[ℝ]SpaceTimeModel) (Er : SpaceModel→ℂ)
    (bs : ContDiffOn ℝ ∞ B O) (ts : ContDiffOn ℝ ∞ T O) (ks : ContDiffOn ℝ ∞ K O)
    (js : ContDiffOn ℝ ∞ J O)
    (ar : ContDiffOn ℝ ∞ (fun y=>((1-Er y)/2).re) O)
    (bi : ContDiffOn ℝ ∞ (fun y=>((1-Er y)/2).im) O)
    (w : SpaceModel→ℝ) (odd : ∀z,w (actualGraphFaceReflect z)= -w z) (dw : DifferentiableAt ℝ w x)
    (Q : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (axes : ∀v : SpaceTimeModel,(Q v 0=0 ∧ Q v 1=0)↔v 0=0 ∧ v 1=0)
    (jx : J x=Q.toContinuousLinearMap.comp (fderiv ℝ (actualStationaryGraphWrittenInclusion w) x))
    (ell : SpaceModel→L[ℝ]ℝ) (rad : ∀v,ell v=0↔v 0=0) (t0 : T x 0=0) (t1 : T x 1=0) :
    let q := fun y=>1+B y (T y) (T y)
    let d := fun y=>Complex.normSq ((1-Er y)/2)
    let G₀ := fun y=>nativeOriginalEndCylinderRankForm (B y) (T y) (d y)
    let G := fun y=>knActualOriginalSectionTransformedMetricCLM (B y) (T y) (dt y) (d y)
    (∀y∈O,0<q y ∧ 0<((1-Er y)/2).re ∧ B y (K y) (K y)<0 ∧ ∀a b,B y a b=B y b a) →
    (∀y∈O,∀v : Tangent,v≠0→0<spinPhysicalQuadratic (actualNativeFiniteFaceGram (G₀ y) (fun i=>J y (endUnitAxis i))) v) →
    (∀y∈P,dt y (T y)=1 ∧ ∀v,dt y (J y v)=0) →
    (∀y∈P,G y (ν y) (ν y)= -1 ∧ (∀v,G y (ν y) (J y v)=0) ∧ 0< -(G y (ν y) (T y))) →
    ∃ (W : Set SpaceModel) (N t : SpaceModel→ℝ),IsOpen W ∧ x∈W ∧ W⊆O ∧
      ContDiffOn ℝ ∞ N W ∧ ContDiffOn ℝ ∞ t W ∧ N x=0 ∧ t x=0 ∧
      (∀y∈W∩P,N y= -(G y (ν y) (T y))) ∧
      (∀y∈W∩P,∀ S : ActualPairSlot,
        S.n= -(G y (ν y) (T y)) → S.p= -(knActualReducedErnstValueAt (Er y)).re → t y=S.t) ∧
      ∀v : SpaceModel,B x (T x) (J x v)/q x=(q x/d x)*G₀ x (T x) (J x v) := by
  intro q d G₀ G good gram clock current
  have ds : ContDiffOn ℝ ∞ d O := by
    simp only [d,Complex.normSq_apply]
    exact (ar.mul ar).add (bi.mul bi)
  have dp (y : SpaceModel) (hy : y∈O) : 0<d y := by
    change 0<Complex.normSq ((1-Er y)/2)
    rw [Complex.normSq_apply]
    exact add_pos_of_pos_of_nonneg (mul_pos (good y hy).2.1 (good y hy).2.1) (mul_self_nonneg _)
  let n := fun y=>actualNativeFiniteFaceFutureNormal (G₀ y) (fun i=>J y (endUnitAxis i))
    (K y+(B y (T y) (K y)) • T y)
  have normals : ContDiffOn ℝ ∞ n O ∧
      ∀y∈O,G₀ y (n y) (n y)= -1 ∧
        G₀ y (n y) (K y+(B y (T y) (K y)) • T y)<0 ∧ ∀ v,G₀ y (n y) (J y v)=0 :=
    the_actual_signed_finite_graph_generates_its_smooth_clock_free_unit_normal_from_only_its_original_regular_axis_and_genuine_positive_three_column_Gram
      O B T K J d bs ts ks js ds
        (fun y hy=>⟨(good y hy).1.ne',dp y hy,(good y hy).2.2.1,(good y hy).2.2.2⟩) gram
  have np (y : SpaceModel) (hy : y∈P) :
      G₀ y (n y) (n y)= -1 ∧ ∀v,G₀ y (n y) (J y v)=0 :=
    ⟨(normals.2 y (sub hy)).1,(normals.2 y (sub hy)).2.2⟩
  have pp (y : SpaceModel) (hy : y∈P) (v : SpaceModel) (ne : v≠0) :
      0<G₀ y (J y v) (J y v) := by
    have ve : v.ofLp≠0 := fun h=>ne (congrArg (WithLp.toLp 2) h)
    rw [actual_native_the_true_finite_face_written_Gram_reads_the_same_actual_quadratic_on_every_section_tangent]
    exact gram y (sub hy) v.ofLp ve
  obtain ⟨_,_,zero,b⟩ := the_actual_odd_finite_collars_positive_normal_orthogonality_forces_its_own_zero_switch_and_its_exact_Ernst_shift_at_the_same_seam
    O P sub x xo xc xz B T n J d bs ts normals.1 js ds (dp x xo).ne' w odd dw Q axes jx ell rad t0 t1
    (fun y hy=>(good y hy).1.ne') (fun y hy=>(np y hy).2)
  obtain ⟨W,N,t,wo,wx,subw,Ns,ts',zero',onPos,onSlot⟩ :=
    the_same_signed_finite_switch_uses_only_the_three_actual_tangents_and_the_same_four_field_receiving_room
      O P oo sub pc x xo B T n ν dt J Er bs ts normals.1 ar bi
      (fun y hy=>⟨(good y hy).1,(good y hy).2.1,(good y hy).2.2.2⟩) clock pp np current
  exact ⟨W,N,t,wo,wx,subw,Ns,ts',(zero' x wx zero).1,(zero' x wx zero).2,onPos,onSlot,b⟩

#print axioms the_same_original_signed_finite_graph_pays_the_true_positive_switch_and_its_zero_trace_from_its_own_regular_axis_without_a_given_normal_or_a_virtual_Killing_clock
end
end EMClassification.Tod3.C30RSeatFlux
