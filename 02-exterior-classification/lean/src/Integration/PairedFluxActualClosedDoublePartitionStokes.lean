import integration_tod3.PairedFluxActualDoubleSeamTest
import integration_tod3.PairedFluxActualPartitionToStokes

/-! The doubled physical switch has two honest half-chart reads.
The seam need not give the same divergence value on both sides:
it has zero volume and zero normal flux. A finite compact physical
partition can sum ordinary full charts and genuine doubled collars
using this a.e. rather than identifying their normal derivatives. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness SpinWeak
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M]

theorem actual_native_same_two_half_switch_aead_boundaries
    (A : ActualSpatialMetricAtlas M) (p : M) (L R : ActualNativeSwitchedCollar A)
    (s : ℝ) (w left right : M→ℝ) (lm : Measurable left) (rm : Measurable right)
    (inside : L.U∩R.U⊆(A.chart p).source)
    (seam : (A.chart p) '' (L.U∩R.U)⊆actualSpaceCubeEquiv ⁻¹' (univ×ˢ ({s}:Set ℝ)))
    (LI : IntegrableOn w L.U A.volume) (RI : IntegrableOn w R.U A.volume)
    (lread : ∀ x∈L.U,left x=L.chartIntegrand (A.chart L.p x))
    (rread : ∀ x∈R.U,right x=R.chartIntegrand (A.chart R.p x))
    (leq : w=ᵐ[A.volume.restrict L.U] left)
    (req : w=ᵐ[A.volume.restrict R.U] right)
    (outerL : L.face L.near=0) (outerR : R.face R.far=0)
    (wallL : ∀ q,actualNativeSpinCollarFace (A.metric L.p) L.field L.far q=0)
    (wallR : ∀ q,actualNativeSpinCollarFace (A.metric R.p) R.field R.near q=0) :
    (∫ x in L.U∪R.U,w x ∂A.volume)=0 := by
  have aeD : AEDisjoint A.volume L.U R.U :=
    actual_native_physical_compact_collar_seam_null A p (L.U∩R.U) (L.meas.inter R.meas) inside s seam
  rw [setIntegral_union₀ aeD R.meas.nullMeasurableSet LI RI,
    integral_congr_ae leq,integral_congr_ae req,
    L.actual_Stokes_in_common_volume left lm lread,R.actual_Stokes_in_common_volume right rm rread,
    L.face_zero_from_actual_normal_zero L.far wallL,R.face_zero_from_actual_normal_zero R.near wallR,
    outerL,outerR,sub_self,add_zero]

/-- Every element is tied to the same physical volume. In a two-sided
element the whole cutoff is shared, but the interior read is only
required almost everywhere on each actual half. -/
structure ActualClosedPhysicalSwitchTile (A : ActualSpatialMetricAtlas M)
    (w : M→ℝ) where
  U : Set M
  measurable : MeasurableSet U
  localShape :
    (∃ C : ActualNativeSwitchedCollar A,U=C.U ∧ ∃ v : M→ℝ,
      Measurable v ∧ (∀ x∈C.U,v x=C.chartIntegrand (A.chart C.p x)) ∧
      w=ᵐ[A.volume.restrict C.U] v ∧ C.face C.far=C.face C.near) ∨
    (∃ (p : M) (L R : ActualNativeSwitchedCollar A) (s : ℝ) (left right : M→ℝ),
      U=L.U∪R.U ∧ Measurable left ∧ Measurable right ∧
      L.U∩R.U⊆(A.chart p).source ∧
      (A.chart p) '' (L.U∩R.U)⊆actualSpaceCubeEquiv ⁻¹' (univ×ˢ ({s}:Set ℝ)) ∧
      (∀ x∈L.U,left x=L.chartIntegrand (A.chart L.p x)) ∧
      (∀ x∈R.U,right x=R.chartIntegrand (A.chart R.p x)) ∧
      w=ᵐ[A.volume.restrict L.U] left ∧ w=ᵐ[A.volume.restrict R.U] right ∧
      L.face L.near=0 ∧ R.face R.far=0 ∧
      (∀ q,actualNativeSpinCollarFace (A.metric L.p) L.field L.far q=0) ∧
      ∀ q,actualNativeSpinCollarFace (A.metric R.p) R.field R.near q=0)

theorem ActualClosedPhysicalSwitchTile.physicalSwitchTile_stokes
    {A : ActualSpatialMetricAtlas M} {w : M→ℝ}
    (C : ActualClosedPhysicalSwitchTile A w) (I : IntegrableOn w C.U A.volume) :
    (∫ x in C.U,w x ∂A.volume)=0 := by
  rcases C.localShape with ⟨T,eq,v,vm,read,H,zero⟩|⟨p,L,R,s,f,g,eq,fm,gm,Q,S,lf,rg,lH,rH,l0,r0,lz,rz⟩
  · rw [eq,integral_congr_ae H,T.actual_Stokes_in_common_volume v vm read,zero,sub_self]
  · rw [eq] at I ⊢
    exact actual_native_same_two_half_switch_aead_boundaries A p L R s w f g fm gm Q S
      (I.mono_set subset_union_left) (I.mono_set subset_union_right) lf rg lH rH l0 r0 lz rz

theorem actual_closed_piecewise_physical_switch_compact_partition
    {I : Type*} (P : Finset I) (A : ActualSpatialMetricAtlas M)
    (K : Set M) (_Km : MeasurableSet K) (D : M→ℝ) (w : I→M→ℝ)
    (C : ∀ i,ActualClosedPhysicalSwitchTile A (w i))
    (sub : ∀ i∈P,(C i).U⊆K) (int : ∀ i∈P,IntegrableOn (w i) K A.volume)
    (off : ∀ i∈P,∀ᵐ x ∂A.volume.restrict K,x∉(C i).U→w i x=0)
    (sum : (fun x=>∑ i∈P,w i x)=ᵐ[A.volume.restrict K] D) :
    (∫ x in K,D x ∂A.volume)=0 := by
  rw [integral_congr_ae sum.symm,integral_finsetSum P int]
  apply Finset.sum_eq_zero
  intro i hi
  have R : (C i).U.indicator (w i)=ᵐ[A.volume.restrict K] w i := by
    filter_upwards [off i hi] with x h
    by_cases H : x∈(C i).U
    · exact indicator_of_mem H _
    · rw [indicator_of_notMem H,h H]
  rw [integral_congr_ae R.symm,integral_indicator (C i).measurable,
    Measure.restrict_restrict (C i).measurable,inter_eq_self_of_subset_left (sub i hi)]
  exact (C i).physicalSwitchTile_stokes ((int i hi).mono_set (sub i hi))

#print axioms actual_native_same_two_half_switch_aead_boundaries
#print axioms ActualClosedPhysicalSwitchTile.physicalSwitchTile_stokes
#print axioms actual_closed_piecewise_physical_switch_compact_partition
end
end EMClassification.Tod3.SwitchedFlux