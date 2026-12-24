import C30RSeatSpin.OriginalPhysicalTheActualFinalSectionRechartsItsSameMetricBothTwoFormsAndKillingShiftOntoEachTrueScaledEnd
import C30RSeatSpin.OriginalPhysicalTheActualLocalOverlappingFiniteGraphRoomsConstructOnePhysicalDoubledAtlasAndItsOriginalReflection
import integration_tod3.SpinActualTheSeparatePhysicalAnnularCoordinateCarriesTheSameMetricAndOrientationInEveryNativeStar

/-! On the actual positive part of a finite signed room, the same
spacetime section writes the local Gram and the original Gauss Gram.
The native changes are the literal changes in the actual quotient,
not new charts or a separately prescribed comparison metric. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic SpinObstruction ChartCovariance
open EMClassification.Tod3.C30RSeatFlux
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false

variable {M Q X : Type*} [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace X]
  [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [ChartedSpace SpaceModel Q] [IsManifold CutModel ∞ Q] {Z : Set M}

def actualSpinOnlyThePositivePartOfTheSameFiniteCrossing
    (U : Set X) (Uo : IsOpen U) [Nonempty U] (e : U≃ₜ Q)
    (K : OpenPartialHomeomorph X SpaceModel) : OpenPartialHomeomorph Q SpaceModel :=
  (e.symm.toOpenPartialHomeomorph.trans (ActualSpatialMetricAtlas.restrictOpenInclusion U Uo)).trans K

theorem the_one_actual_physical_section_makes_its_signed_finite_crossing_compatible_in_both_directions_with_every_literal_original_positive_Gauss_room
    (U : Set X) (Uo : IsOpen U) [Nonempty U] (e : U≃ₜ Q)
    (C : ActualSpatialMetricAtlas Q) (P : RestActualNativeSection C Z) (g : MetricField M)
    (cf : ∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart p) (C.chart p).source)
    (cb : ∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart p).symm (C.chart p).target)
    (cGram : ∀p y,y∈(C.chart p).target→C.metric p y=P.nativeForm g p y)
    (K : ActualSpinMetricDoubleRoom X) :
    let k := actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo e K.chart
    ContMDiffOn CutModel NativeSpaceModel ∞ k k.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    (∀y∈k.target,K.gram y=restMassActualNativeSpatialSectionPull (P.lift ∘ k.symm) g y) →
    ∀p : U,∀x,x∈K.chart.source →
      let O := actualSpinNativeOriginalDoubleInteriorRoom U Uo e C p
      x∈O.chart.source → O.compatibleAt K x ∧ K.compatibleAt O x := by
  intro k kf kb kGram p x hx O ho
  let I := ActualSpatialMetricAtlas.restrictOpenInclusion U Uo
  let c := C.chart (e p)
  have Isrc : I.source=univ := Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _
  have Itar : I.target=U := ActualSpatialMetricAtlas.restrictOpenInclusion_target U Uo
  have Iread (v : U) : I v=v.val := ActualSpatialMetricAtlas.restrictOpenInclusion_apply U Uo v
  have xu : x∈U := Itar ▸ (show x∈I.target from ho.1)
  let q₁ : U := ⟨x,xu⟩
  let q := e q₁
  have posInv : I.symm x=q₁ := by
    rw [←show I q₁=x from Iread q₁]
    exact I.left_inv (Isrc.symm ▸ mem_univ q₁)
  have ks : q∈k.source := by
    change q∈((e.symm.toOpenPartialHomeomorph.trans I).trans K.chart).source
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source,Isrc,preimage_univ,inter_univ,univ_inter]
    change K.chart.source (I (e.symm q))
    rw [show e.symm q=q₁ from e.symm_apply_apply _,Iread q₁]
    exact hx
  have cs : q∈c.source := by
    have old : c (e (I.symm x))=O.chart x := rfl
    have h : (e (I.symm x))∈c.source := ho.2.2
    rwa [posInv] at h
  have kr : k q=K.chart x := by
    change K.chart (I (e.symm q))=_
    rw [show e.symm q=q₁ from e.symm_apply_apply _,Iread q₁]
  have cr : c q=O.chart x := by
    change c q=c (e (I.symm x))
    rw [posInv]
  have F : O.chart ∘ K.chart.symm=c ∘ k.symm := rfl
  have B : K.chart ∘ O.chart.symm=k ∘ c.symm := rfl
  obtain ⟨smoothNative,trueMetric,_⟩ :=
    one_actual_section_restricts_every_spacetime_bilinear_and_covector_by_the_same_true_scaled_end_columns
      P k (e p) q ks cs kb (cf (e p))
  have smoothK : ContDiffAt ℝ ∞ (O.chart ∘ K.chart.symm) (K.chart x) := by
    rw [F,←kr]
    exact smoothNative
  have oldTo : ContMDiffAt NativeSpaceModel CutModel ∞ c.symm (c q) :=
    (cb (e p)).contMDiffAt (c.open_target.mem_nhds (c.map_source cs))
  have newRead : ContMDiffAt CutModel NativeSpaceModel ∞ k (c.symm (c q)) := by
    rw [c.left_inv cs]
    exact kf.contMDiffAt (k.open_source.mem_nhds ks)
  have smoothO : ContDiffAt ℝ ∞ (K.chart ∘ O.chart.symm) (O.chart x) := by
    rw [B,←cr]
    exact contMDiffAt_iff_contDiffAt.mp (newRead.comp (c q) oldTo)
  let L := actualSpinAnnularDerivative K.chart O.chart (K.chart x)
  let R := actualSpinAnnularDerivative O.chart K.chart (O.chart x)
  have Lread : L=actualSpatialTransferMatrix (fderiv ℝ (c ∘ k.symm) (k q)) := by
    change actualSpatialTransferMatrix (fderiv ℝ (O.chart ∘ K.chart.symm) (K.chart x))=_
    rw [F,←kr]
  have H : K.gram (K.chart x)=L.transpose*O.gram (O.chart x)*L := by
    rw [Lread,←kr,←cr,kGram _ (k.map_source ks)]
    change restMassActualNativeSpatialSectionPull (P.lift ∘ k.symm) g (k q)=
      _ * C.metric (e p) (c q) * _
    rw [cGram _ _ (c.map_source cs)]
    exact trueMetric g
  have back : L*R=1 :=
    (actual_spin_the_two_real_annular_reading_directions_have_mutually_inverse_jacobians
      K.chart O.chart x hx ho (smoothK.differentiableAt (by simp))
      (smoothO.differentiableAt (by simp))).2
  refine ⟨⟨smoothO,?_⟩,⟨smoothK,?_⟩⟩
  · unfold actualNativeSpatialMetricPull
    change O.gram (O.chart x)=R.transpose*K.gram (K.chart (O.chart.symm (O.chart x)))*R
    rw [O.chart.left_inv ho,H]
    symm
    calc
      _=(L*R).transpose*O.gram (O.chart x)*(L*R) := by rw [Matrix.transpose_mul]; noncomm_ring
      _=_ := by rw [back,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
  · unfold actualNativeSpatialMetricPull
    change K.gram (K.chart x)=L.transpose*O.gram (O.chart (K.chart.symm (K.chart x)))*L
    rwa [K.chart.left_inv hx]

#print axioms the_one_actual_physical_section_makes_its_signed_finite_crossing_compatible_in_both_directions_with_every_literal_original_positive_Gauss_room
end
end EMClassification.Tod3.SpinEnd
