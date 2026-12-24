import TOD6_ACTUAL_DISTRIBUTION_PARTITION_R3
import TOD6_ACTUAL_PARTITION_OFF_GRAPH_R2
import TOD6_ACTUAL_DISTRIBUTION_SUPPORT_R2
import TOD6_ACTUAL_CUTOFF_COMPACT_SET_R2

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The distribution's relative support lies on the physical
frontier itself. A test on either open side has zero integral
using the actual compact divergence inside its small chart. -/
theorem actualNullAreaSupport_subset_frontier {P V : Set M}
    (hP : IsOpen P) (hV : IsOpen V) :
    H.actualNullAreaSupport P V ⊆ frontier P := by
  intro x hx
  by_contra hOff
  let e := extChartAt STModel x
  let W₀ := V ∩ e.source
  have hW₀ : IsOpen W₀ := hV.inter (isOpen_extChartAt_source x)
  have hxW₀ : x ∈ W₀ := ⟨hx.1,mem_extChartAt_source x⟩
  have hTest (O : Set M) (hO : IsOpen O) (hxO : x ∈ O) (hOV : O ⊆ W₀)
      (hSide : O ⊆ P ∨ Disjoint O P) : False := by
    obtain ⟨φ,hφ,hK,hSupp,hNe⟩ := H.actualNullAreaSupport_nonzero_test
      hO (hOV.trans inter_subset_left) hx hxO
    obtain ⟨w,hw,hwK,hwS,hwOne,_hwRange⟩ := H.actualSmoothCutoff_onCompact hK hO hSupp
    have hi := H.actualNullAreaDistribution_partition_fields ({0} : Finset ℕ) (fun _ => w) hφ
      (fun _ _ => ⟨hw,hwK⟩) (fun q hq => by simpa only [Finset.sum_singleton,Pi.one_apply] using hwOne hq) P
    have h0 : (∫ q in P, H.actualNullAreaPartitionDivergence w φ q ∂H.actualLorentzVolume) = 0 := by
      rcases hSide with hIn | hOut
      · exact H.actualNullAreaPartitionDivergence_integral_zero_one_chart hw hφ hwK x
          (hwS.trans (hOV.trans inter_subset_right)) hP.measurableSet (hwS.trans hIn)
      · exact H.actualNullAreaPartitionDivergence_zero_outside (hOut.mono_left hwS)
    apply hNe
    simpa only [actualNullAreaDistribution,Finset.sum_singleton,h0] using hi
  by_cases hxP : x ∈ P
  · exact hTest (W₀ ∩ P) (hW₀.inter hP) ⟨hxW₀,hxP⟩ inter_subset_left (Or.inl inter_subset_right)
  · have hxC : x ∉ closure P := fun hh => hOff ⟨hh,fun hi => hxP (interior_subset hi)⟩
    exact hTest (W₀ ∩ (closure P)ᶜ) (hW₀.inter isClosed_closure.isOpen_compl)
      ⟨hxW₀,hxC⟩ inter_subset_left (Or.inr (disjoint_left.mpr (fun _ hy hz => hy.2 (subset_closure hz))))

theorem actualNullAreaSupport_subset_horizon {V : Set M} (hV : IsOpen V) :
    H.actualNullAreaSupport (chronoPast H.g H.timeDirection H.saturatedEnd) V ⊆ H.HplusClosed := by
  apply H.actualNullAreaSupport_subset_frontier _ hV
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨q,hq,hxq⟩
  have ho := chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction q
  exact Filter.mem_of_superset (ho.mem_nhds hxq) (fun _ hy => ⟨q,hq,hy⟩)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaSupport_subset_frontier
#print axioms EMClassification.ClassificationInput.actualNullAreaSupport_subset_horizon
