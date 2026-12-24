import C30RSeatSpin.OriginalPhysicalTheSameNativeClockAndLiteralMaterialSphereProductsPayTheForwardRawCoresWithoutAnyOldEnergy
import C30RSeatSpin.OriginalPhysicalTheSameOrbitEndRosterAndLiteralDoubleChartsProduceTheCompleteNativeHeightBookR3

/-! The analytic boundary collars use the normalized physical logarithmic
clock, not the topological raw material reparametrization of the branch
recognition theorem. The original normalized atlas already supplies their
exact cut parameters, both angular and radial reads, and compact core. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Tod4 RestHarmonic SpinEnd
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

theorem the_same_actual_normalized_log_charts_supply_the_literal_unshifted_smooth_spin_dirac_collars_and_all_compact_truncations
    {X I:Type*} [TopologicalSpace X] [ChartedSpace SpaceModel X] [Fintype I]
    {Y:I→Type*} [∀i,TopologicalSpace (Y i)]
    (C:ActualGraphNativeLogClockCollars X I)
    (e:∀i,OpenPartialHomeomorph X (ℝ×Y i)) (a:I→ℝ)
    (target:∀i,(e i).target=Ioi (a i)×ˢ(univ:Set (Y i)))
    (room:∀i,(C.room i:Set X)=(e i).source)
    (depth:∀i,C.depth i=fun q=>(e i q).1)
    (ds:∀i,ContMDiffOn CutModel RModel ∞ (C.depth i) (C.room i)) :
    ∃ W:∀i,ActualTopologicalProductCollar X (Y i),
      (∀i,(W i).lower=max (C.start i) (a i)) ∧
      (∀i,((W i).U:Set X)=(C.above i (W i).lower:Set X)) ∧
      (∀i,∀q∈((W i).U:Set X),actualSpinRawOriginalCollarClock (W i) q=C.depth i q) ∧
      (∀i,∀z:Y i×Ioi (W i).lower,((W i).coordinates.symm z).val=(e i).symm (z.2.val,z.1)) ∧
      (∀i,ContMDiffOn CutModel RModel ∞ (actualSpinRawOriginalCollarClock (W i)) (W i).U) ∧
      Pairwise (fun i j=>Disjoint ((W i).U:Set X) ((W j).U:Set X)) ∧
      ∀b:I→ℝ,(∀i,(W i).lower<b i)→
        IsCompact (originalDistinctAngularEndCut W b (Finset.univ:Finset I)) := by
  classical
  let d (i:I):ℝ:=max (C.start i) (a i)
  have closed (i:I) (s:ℝ) (h:d i<s) : IsClosed {q:X|q∈(e i).source ∧ s≤(e i q).1} := by
    have c:=C.closedHigh i s ((le_max_left _ _).trans h.le)
    rw [room i,depth i] at c
    exact c
  let W (i:I):ActualTopologicalProductCollar X (Y i) :=
    originalPhysicalLogCollarOfNativeChart (e i) (target i) (le_max_right _ _) (closed i)
  have sub (i:I) : ((W i).U:Set X)⊆(C.room i:Set X) :=
    fun q h=>show q∈(C.room i:Set X) from (room i).symm ▸ h.1
  have read (i:I) (q:X) (hq:q∈((W i).U:Set X)) :
      actualSpinRawOriginalCollarClock (W i) q=C.depth i q := by
    rw [actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate (W i) q hq]
    exact (congrFun (depth i) q).symm
  refine ⟨W,(fun _=>rfl),?_,read,(fun i z=>rfl),?_,?_,?_⟩
  · intro i
    change {q:X|q∈(e i).source ∧ d i<(e i q).1}=
      (C.room i:Set X)∩(C.depth i) ⁻¹' Ioi (d i)
    rw [room i,depth i] <;> rfl
  · intro i
    exact ((ds i).mono (sub i)).congr (fun {q} hq=>read i q hq)
  · intro i j ne
    exact (C.separate i j ne).mono (sub i) (sub j)
  · intro b late
    have ready (i:I):C.start i≤b i :=
      (le_max_left (C.start i) (a i)).trans (late i).le
    have comp:=c30rTod5_the_old_native_log_clock_book_has_compact_complement_at_every_later_individual_depth C b ready
    have eq (i:I):(W i).closedCore (b i)=((C.room i:Set X)∩(C.depth i) ⁻¹' Ioi (b i))ᶜ := by
      rw [the_physical_late_log_collar_has_exactly_the_old_strict_tail_at_each_later_cut
        (e i) (target i) (le_max_right _ _) (closed i) (late i),room i,depth i] <;> rfl
    convert comp using 1
    ext q
    change (∀i∈(Finset.univ:Finset I),q∈(W i).closedCore (b i)) ↔
      q∈(⋃i,(C.room i:Set X)∩(C.depth i) ⁻¹' Ioi (b i))ᶜ
    simp only [Finset.mem_univ,true_implies,eq,mem_compl_iff,mem_iUnion,not_exists]

#print axioms the_same_actual_normalized_log_charts_supply_the_literal_unshifted_smooth_spin_dirac_collars_and_all_compact_truncations
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
