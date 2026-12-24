import C30RSeatSpin.OriginalPhysicalTheSameMixedEndWriterKeepsTheTrueStationaryFieldAndAllItsAngularFluxRowsUnderTheActualSignedUnitsR3
import C30RSeatSpin.OriginalPhysicalAtTheSameFixedFiniteSeamTheActualOddTimeAndEvenStationaryColumnSupplyTheStrictDenominatorOnASymmetricRoomR2
import TOD6_HORIZON_CHART_BILINEAR_DETERMINANT_INJECTIVE

/-! No new observer or metric is chosen. On the same signed physical
room, invert its actual linear null ruler, transport the original
stationary vector, and keep the two measured metrics, one physical
positive event, reflection and safe rank denominator together. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix TopologicalSpace
open Tod4 SpinEnd SpinClifford Recovery StationaryRicci StationaryTransform RestHarmonic ChartCovariance
open EMClassification.C30RSeatEnds
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => SpaceTimeModel
local notation "Sg" => actualGraphFaceMetricSign
local notation "Rr" => actualFaceReflectLinear
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}

private theorem tod2FiniteMeasuredPairOfTheSameCoordinateMatrix
    (G:Cov2)(z:E)(sym:(G z).transpose=G z)(u v:E):
    chartB G z u v=actualFillingPair4 (G z) u v:=by
  rw [chartB_eval,actualFillingPair4]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  have swap:G z j i=G z i j:=congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j) sym
  rw [swap];ring

private theorem tod2NullRelabelRespectsTheTrueSignedReflection (μ ν:ℝ)(z:E):
    c30rTod6PhysicalNullRelabel μ ν (Rr z)=Rr (c30rTod6PhysicalNullRelabel μ ν z):=by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [c30rTod6PhysicalNullRelabel,actualFaceReflectLinear_slot,
    show Sg 0=(-1:ℝ) by rfl,show Sg 1=(-1:ℝ) by rfl,
    show Sg 2=(1:ℝ) by rfl,show Sg 3=(1:ℝ) by rfl,
    ContinuousLinearMap.smulRight_apply,eAxis,axisRead] <;> ring

private theorem tod2SignedOddTimeColumn:Rr (eAxis 0)= -eAxis 0:=by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [actualFaceReflectLinear_slot, eAxis,
    show Sg 0=(-1:ℝ) by rfl,show Sg 1=(-1:ℝ) by rfl,
    show Sg 2=(1:ℝ) by rfl,show Sg 3=(1:ℝ) by rfl]

theorem c30rTod2_the_same_measured_linear_physical_units_are_an_equivalence_from_their_own_nondegenerate_pullback
    (C:E→L[ℝ]E)(g:Cov2)(p:E)(nd:IsUnit ((actualCoordinatePull C g p).det)):
    ∃L:E≃L[ℝ]E,∀z,L z=C z:=by
  have slot(u v:E):chartB (actualCoordinatePull C g) p u v=chartB g (C p) (C u) (C v):=by
    rw [rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots C g p C.differentiableAt u v,C.fderiv]
  have inj:Function.Injective C:=by
    intro u v h
    apply horizon_chartB_injective_of_det (actualCoordinatePull C g) p nd
    ext w
    rw [slot,slot,h]
  have surj:Function.Surjective C:=
    (LinearMap.injective_iff_surjective (f := C.toLinearMap)).mp inj
  let L: E≃L[ℝ]E:=(LinearEquiv.ofBijective C.toLinearMap ⟨inj,surj⟩).toContinuousLinearEquiv
  exact ⟨L,fun _=>rfl⟩

theorem c30rTod2_the_same_measured_signed_chamber_and_its_actual_raw_stationary_vector_supply_one_symmetric_Gauss_room_with_the_original_two_metric_reads
    (Qe:ActualNormalizedErnstPotentials H)(X:E→M)(g:ℝ→Cov2)(μ ν:ℝ)(raw W:Opens E)
    (data:c30rTod6MeasuredClosedPhysicalChart g
      (fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) μ ν raw W)
    (O:Set E)(Oo:IsOpen O)(V:E→E)(Vs:ContDiffOn ℝ ∞ V O)
    (even:∀z∈O,Rr (V z)=V (Rr z))(p:E)(pW:p∈W)(pf:Rr p=p)
    (pO:(c30rTod6PhysicalNullRelabel μ ν) p∈O)
    (rawX:∀z∈O,0<z 0→0<z 1→ContMDiffAt STModel STModel ∞ X z ∧
      mfderiv STModel STModel X z (V z)=H.T (X z)):
    let C:=c30rTod6PhysicalNullRelabel μ ν
    let F:=X ∘ C
    let G:=fun s=>actualCoordinatePull C (g s)
    let B:=chartB (G 1)
    let A:=G 0
    ∃ (L:E≃L[ℝ]E)(U:Set E),
      let T:=fun z:E=>L.symm (V (L z))
      (∀z,L z=C z) ∧ IsOpen U ∧ p∈U ∧ U⊆(W:Set E) ∧ U⊆C ⁻¹' O ∧ MapsTo Rr U U ∧
      ContDiffOn ℝ ∞ B U ∧ ContDiffOn ℝ ∞ T U ∧ (∀i j,ContDiffOn ℝ ∞ (fun z=>A z i j) U) ∧
      (∀z∈U,T (Rr z)=Rr (T z)) ∧
      (∀z u v,B (Rr z) (Rr u) (Rr v)=B z u v) ∧ actualGraphFaceMetricPull A=A ∧
      (∀z∈U,B z (eAxis 0) (eAxis 0)<0 ∧ chartB A z (eAxis 0) (eAxis 0)<0 ∧
        (1/2:ℝ)<1+B z (T z) (T z)) ∧
      (∀z∈U,(A z).transpose=A z ∧ IsUnit (A z).det ∧
        ∃D:E≃L[ℝ]E,∀u v,chartB A z u v=graphMinkowskiPair (D u) (D v)) ∧
      ∀z∈U,0<C z 0→0<C z 1→
        ContMDiffAt STModel STModel ∞ F z ∧
        mfderiv STModel STModel F z (T z)=H.T (F z) ∧
        ∀u v,B z u v=H.g (F z) (mfderiv STModel STModel F z u) (mfderiv STModel STModel F z v) ∧
          chartB A z u v=c30rGlobalSharpTensor Qe 0 (F z)
            (mfderiv STModel STModel F z u) (mfderiv STModel STModel F z v):=by
  intro C F G B A
  obtain ⟨Bs,As,Bturn,Aturn,time,lor,rawRead⟩:=
    c30rTod2_the_genuine_closed_finite_shape_already_pays_both_signed_gauss_tensors_and_their_exact_original_positive_spacetime_readings
      Qe X g μ ν raw W data
  obtain ⟨L,Lread⟩:=c30rTod2_the_same_measured_linear_physical_units_are_an_equivalence_from_their_own_nondegenerate_pullback
    C (g 0) p (lor p pW).2.1
  have eq:(L:E→E)=(C:E→E):=funext Lread
  have comm(z:E):L (Rr z)=Rr (L z):=by rw [Lread,Lread]; exact tod2NullRelabelRespectsTheTrueSignedReflection μ ν z
  let P:Set E:=O∩{z:E|0<z 0∧0<z 1}
  obtain ⟨Ts,Tturn,Tpush⟩:=
    c30rTod2_the_same_original_signed_vector_transports_its_parity_and_exact_original_push_through_its_true_linear_normal_units
      H L comm X V O P inter_subset_left Vs even
      (fun z hz=>(rawX z hz.1 hz.2.1 hz.2.2).1) (fun z hz=>(rawX z hz.1 hz.2.1 hz.2.2).2)
  let I:=(W:Set E)∩C ⁻¹' O
  have Io:IsOpen I:=W.isOpen.inter (Oo.preimage C.continuous)
  have pI:p∈I:=⟨pW,pO⟩
  let T:=fun z:E=>L.symm (V (L z))
  have Isub:I⊆L ⁻¹' O:=by intro z hz;change L z∈O; rw [Lread];exact hz.2
  have TsI:ContDiffOn ℝ ∞ T I:=Ts.mono Isub
  have o1:(1:ℝ)∈Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
  have g1:∃D:E≃L[ℝ]E,∀u v,B p u v=graphMinkowskiPair (D u) (D v):=by
    have pay:=(data.2.2 1 o1).2 p pW
    obtain ⟨D,read⟩:=pay.2.2.2.2.1
    exact ⟨D,fun u v=>(tod2FiniteMeasuredPairOfTheSameCoordinateMatrix (G 1) p pay.2.2.2.1 u v).trans (read u v)⟩
  obtain ⟨_,U,Uo,pU,sub,maps,safe⟩:=
    the_original_signed_finite_metric_and_its_odd_timelike_and_even_stationary_vectors_produce_the_positive_rank_denominator_in_the_same_symmetric_open_room
      I Io p pI pf B T (eAxis 0) (Bs.continuousOn.mono inter_subset_left) TsI.continuousOn
      tod2SignedOddTimeColumn (Tturn p (Isub pI)) (Bturn p) (time p pW).1 g1
  have uW:U⊆W:=sub.trans inter_subset_left
  have uO:U⊆C ⁻¹' O:=sub.trans inter_subset_right
  refine ⟨L,U,Lread,Uo,pU,uW,uO,maps,Bs.mono uW,TsI.mono sub,fun i j=>(As i j).mono uW,
    (fun z hz=>Tturn z (Isub (sub hz))),Bturn,Aturn,?_,(fun z hz=>lor z (uW hz)),?_⟩
  · intro z hz
    exact ⟨(time z (uW hz)).1,(time z (uW hz)).2,safe z hz⟩
  · intro z hz za zb
    have x:=rawX (C z) (uO hz) za zb
    have zP:L z∈P:=by rw [Lread];exact ⟨uO hz,za,zb⟩
    have read:=Tpush z zP
    change ContMDiffAt STModel STModel ∞ (X ∘ (L:E→E)) z ∧
      mfderiv STModel STModel (X ∘ (L:E→E)) z (T z)=H.T (X (L z)) at read
    rw [eq] at read
    exact ⟨read.1,read.2,(rawRead z (uW hz) za zb x.1).2⟩

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_same_measured_linear_physical_units_are_an_equivalence_from_their_own_nondegenerate_pullback
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_same_measured_signed_chamber_and_its_actual_raw_stationary_vector_supply_one_symmetric_Gauss_room_with_the_original_two_metric_reads
