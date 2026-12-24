import TOD4_TOD5_GRAPH_ACTUAL_EVERY_COMPACT_BLOCK_OF_THE_ORIGINAL_ORBIT_SPACE_OWNS_ONE_AFFINE_TEMPORAL_CLOCK_ON_ITS_WHOLE_TRUE_STATIONARY_SATURATION_R8
import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_TRUE_COMPACT_TIMELIKE_PATHS_PAY_EVERY_NORMALIZED_STATIONARY_HEIGHT_WITH_ONLY_INTERIOR_DERIVATIVES_R7

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 16000000 in
/-- C30R (time) and §5 matching: the compact union of the physical
initial zero-clock annuli chooses a fixed original far-line bracket
and its one actual compact diamond. The later transition may be as
long as needed: an arbitrary compact enlargement of the quotient
core is admitted without increasing this initial offset. Only the
same compact two-way physical curves are used for the comparison. -/
theorem ClassificationInput.actualGraph_the_initial_native_annuli_fix_a_stationary_temporal_core_clock_bound_before_any_later_transition
    (H : ClassificationInput (M:=M) (S:=S)) (z : SpaceModel) (zR : H.R<‖z‖) :
    let Q := OrbitSpace H.flow H.outside
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    let D := H.actualOutsideOpen
    ∀ (e : D≃ℝ×Q)
      (_eS : ContMDiff STModel (RModel.prod CutModel) ∞ e)
      (_eI : ContMDiff (RModel.prod CutModel) STModel ∞ e.symm)
      (_flow : ∀ s q,(e.symm (s,q)).val=H.flow.eval s (e.symm (0,q)).val)
      (I : Set D),IsCompact I →
    ∃ B>0,∀ K : Set Q,IsCompact K→
      ∃ (O : Set Q) (u : M→ℝ),IsOpen O∧K⊆O∧
        ContMDiffOn STModel RModel ∞ u H.outside ∧
        u (H.selectedEnd.ι z)=0 ∧
        (∀ (p : D) (s : ℝ),u (H.flow.eval s p.val)=s+u p.val) ∧
        (∀ (p : D),(e p).2∈O→∀ w : TVec p.val,
          FutureCausal H.g H.timeDirection p.val w→
          0<actualStationaryRealTangent (mfderiv STModel RModel u p.val w)) ∧
        ∀ p∈I,|u p.val|<B := by
  dsimp only
  let Q := OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  let D := H.actualOutsideOpen
  intro e eS eI flow I IC
  obtain ⟨a,b,L,LC,LD,paths⟩ :=
    H.actualGraph_the_original_compact_core_and_one_true_outer_line_pay_a_fixed_compact_timelike_path_window z zR I IC
  let p₀ : D := (H.actualTailCut ⟨z,zR⟩).val
  have p₀v : p₀.val=H.selectedEnd.ι z := H.actualTailCut_val ⟨z,zR⟩
  let B := 1+|a|+|b|
  have Bp : 0<B := by dsimp only [B]; positivity
  refine ⟨B,Bp,?_⟩
  intro K KC
  let j : L→D := fun q=>⟨q.val,LD q.property⟩
  have jc : Continuous j := continuous_subtype_val.subtype_mk _
  let proj (p : D) := (e p).2
  have projC : Continuous proj := continuous_snd.comp eS.continuous
  let : CompactSpace L := isCompact_iff_compactSpace.mp LC
  let P := Set.range (proj∘j)
  have PC : IsCompact P := isCompact_range (projC.comp jc)
  let G := insert (proj p₀) (K∪P)
  have GC : IsCompact G := (KC.union PC).insert _
  have GN : G.Nonempty := ⟨proj p₀,mem_insert _ _⟩
  obtain ⟨O,v,Oo,GO,vS,vAffine,vPositive⟩ :=
    H.actualGraph_every_original_compact_orbit_block_supplies_one_affine_temporal_clock_on_its_true_saturation
      z zR e eS eI flow G GC GN
  have KO : K⊆O := fun _ h=>GO (mem_insert_of_mem _ (Or.inl h))
  have Lpos (p : M) (Pp : p∈L) (w : TVec p)
      (hw : FutureTimelike H.g H.timeDirection p w) :
      @LE.le ℝ (inferInstance : LE ℝ) 0 (mfderiv STModel RModel v p w) := by
    let x : L := ⟨p,Pp⟩
    have hg : proj (j x)∈G := mem_insert_of_mem _ (Or.inr ⟨x,rfl⟩)
    exact (vPositive (j x) (GO hg) w ⟨hw.1.le,hw.2⟩).le
  let u (p : M) := v p-v p₀.val
  have uS : ContMDiffOn STModel RModel ∞ u H.outside := vS.sub contMDiffOn_const
  have aff (p : D) (s : ℝ) : u (H.flow.eval s p.val)=s+u p.val := by
    change v (H.flow.eval s p.val)-v p₀.val=s+(v p.val-v p₀.val)
    rw [vAffine p s]
    ring
  have cov (p : D) : mfderiv STModel RModel u p.val=mfderiv STModel RModel v p.val := by
    let f : ℝ→ℝ := fun x=>x-v p₀.val
    have J : HasFDerivAt f (ContinuousLinearMap.id ℝ ℝ) (v p.val) :=
      (hasFDerivAt_id (v p.val)).sub_const (v p₀.val)
    have F : MDifferentiableAt RModel RModel f (v p.val) :=
      J.differentiableAt.mdifferentiableAt
    have V : MDifferentiableAt STModel RModel v p.val :=
      (vS.contMDiffAt (H.actualOutside_isOpen.mem_nhds p.property)).mdifferentiableAt (by simp)
    change mfderiv STModel RModel (f∘v) p.val=mfderiv STModel RModel v p.val
    rw [mfderiv_comp p.val F V,mfderiv_eq_fderiv,J.fderiv]
    rfl
  refine ⟨O,u,Oo,KO,uS,?_,aff,?_,?_⟩
  · rw [←p₀v]; exact sub_self _
  · intro p Pp w W
    rw [cov p]
    exact vPositive p Pp w W
  · intro p Pp
    have v1 : ContMDiffOn STModel RModel 1 v H.outside := vS.of_le (by simp)
    have low := actualGraph_the_same_differentiable_physical_clock_is_monotone_along_its_real_timelike_carrier_chain
      H.g H.timeDirection L H.outside H.actualOutside_isOpen LD v v1 Lpos (paths p Pp).1
    have high := actualGraph_the_same_differentiable_physical_clock_is_monotone_along_its_real_timelike_carrier_chain
      H.g H.timeDirection L H.outside H.actualOutside_isOpen LD v v1 Lpos (paths p Pp).2
    change v (H.flow.eval a (H.selectedEnd.ι z))≤v p.val at low
    change v p.val≤v (H.flow.eval b (H.selectedEnd.ι z)) at high
    rw [←p₀v,vAffine p₀ a] at low
    rw [←p₀v,vAffine p₀ b] at high
    have l : -B<a := by dsimp only [B]; linarith only [neg_abs_le a,abs_nonneg b]
    have r : b<B := by dsimp only [B]; linarith only [le_abs_self b,abs_nonneg a]
    apply abs_lt.mpr
    change -B<v p.val-v p₀.val ∧ v p.val-v p₀.val<B
    constructor <;> linarith only [low,high,l,r]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualGraph_the_initial_native_annuli_fix_a_stationary_temporal_core_clock_bound_before_any_later_transition
