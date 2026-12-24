import DOC_ACTUAL_FLOWBOX_ORBIT_PROJECTION_R2
import DOC_ACTUAL_FLOWBOX_LOCAL_AFFINE_TIME_R2
import DOC_ACTUAL_FLOWBOX_ORBIT_PARTITION

open Set Function
open scoped Manifold ContDiff Topology BigOperators
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem affine_finsum_shift_of_sum_one {ι : Type*}
    (w f g : ι → ℝ) (t : ℝ)
    (hf : (Function.support w).Finite) (hw : ∑ᶠ i, w i = 1)
    (hshift : ∀ i, w i ≠ 0 → g i = t + f i) :
    (∑ᶠ i, w i * g i) = t + ∑ᶠ i, w i * f i := by
  classical
  let s := hf.toFinset
  have hs : Function.support w ⊆ (s : Set ι) := by
    intro i hi
    exact hf.mem_toFinset.mpr hi
  have support_mul (h : ι → ℝ) : Function.support (fun i => w i * h i) ⊆ (s : Set ι) := by
    intro i hi
    apply hs
    intro hz
    exact hi (by simp only [hz, zero_mul])
  have hwfin : ∑ i ∈ s, w i = 1 := (finsum_eq_sum_of_support_subset _ hs).symm.trans hw
  rw [finsum_eq_sum_of_support_subset _ (support_mul g),
    finsum_eq_sum_of_support_subset _ (support_mul f)]
  calc
    (∑ i ∈ s, w i * g i) = ∑ i ∈ s, w i * (t + f i) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases ho : w i = 0
      · simp only [ho,zero_mul]
      · rw [hshift i ho]
    _ = (∑ i ∈ s, w i) * t + ∑ i ∈ s, w i * f i := by
      simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul]
    _ = t + ∑ i ∈ s, w i * f i := by rw [hwfin,one_mul]

theorem ClassificationInput.actualGlobalAffineTime
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ t : H.actualOutsideOpen → ℝ, ContMDiff STModel RModel ∞ t ∧
      ∀ (s : ℝ) (x : H.actualOutsideOpen),
        t (restrictedOrbitFlow H.flow H.outside (fun a _ hy => H.outside_stationary a hy) s x) =
          s + t x := by
  classical
  let N := H.actualOutsideOpen
  let Q := OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ((⊤ : ENat) : WithTop ENat) Q := H.actualOrbitIsManifold
  let π : N → Q := H.actualOrbitProjection
  let D (q : Q) := (H.actualOrbitAtlasChoice q).slice
  let C (q : Q) := (H.actualOrbitAtlasChoice q).chartData
  let V (q : Q) : Set N := π ⁻¹' (C q).chart.source
  have hπ : ContMDiff STModel CutModel ∞ π := H.actualOrbitProjection_smooth
  obtain ⟨ρ,hρ⟩ := H.actualOrbitSmoothPartition
  let P : SmoothPartitionOfUnity Q STModel N univ :=
    { toFun := fun q => ⟨fun x => ρ q (π x),(ρ q).contMDiff.comp hπ⟩
      locallyFinite' := ρ.locallyFinite.preimage_continuous hπ.continuous
      nonneg' := fun q x => ρ.nonneg q (π x)
      sum_eq_one' := fun x _ => ρ.sum_eq_one (mem_univ (π x))
      sum_le_one' := fun x => ρ.sum_le_one (π x) }
  have hPV : P.IsSubordinate V := by
    intro q
    have hs : Function.support (P q) ⊆ π ⁻¹' tsupport (ρ q) := by
      intro x hx
      have he : P q x = ρ q (π x) := rfl
      have hm : π x ∈ Function.support (ρ q) := fun hz => hx (he.trans hz)
      exact Set.mem_preimage.mpr (subset_closure hm)
    have hc : IsClosed (π ⁻¹' tsupport (ρ q)) := isClosed_closure.preimage hπ.continuous
    exact (closure_minimal hs hc).trans (preimage_mono (hρ q))
  have hv (q : Q) : IsOpen (V q) := (C q).chart.open_source.preimage hπ.continuous
  let T (q : Q) (y : N) : ℝ := (D q).localAffineTime y.val
  have hT (q : Q) : ContMDiffOn STModel RModel ∞ (T q) (V q) := by
    refine (D q).localAffineTime_contMDiffOn.comp
      (contMDiff_subtype_val (I:=STModel) (U:=N)).contMDiffOn ?_
    intro y hy
    have hys : (show H.outside from y) ∈ range (D q).saturatedMap := by
      rw [(C q).saturatedMap_range]
      exact hy
    obtain ⟨u,hu⟩ := hys
    exact ⟨u,congrArg Subtype.val hu⟩
  let t : N → ℝ := fun x => ∑ᶠ q, P q x * T q x
  have ht : ContMDiff STModel RModel ∞ t := by
    exact hPV.contMDiff_finsum_smul hv hT
  refine ⟨t,ht,?_⟩
  intro s x
  let y : N := restrictedOrbitFlow H.flow H.outside (fun a _ h => H.outside_stationary a h) s x
  have hy : π y = π x := by
    have he : π x = π y := Quotient.sound ⟨s,rfl⟩
    exact he.symm
  change (∑ᶠ q, ρ q (π y) * T q y) = s + ∑ᶠ q, ρ q (π x) * T q x
  rw [hy]
  refine affine_finsum_shift_of_sum_one (fun q => ρ q (π x)) (fun q => T q x)
    (fun q => T q y) s (ρ.locallyFinite.point_finite (π x)) (ρ.sum_eq_one (mem_univ (π x))) ?_
  intro q hw
  have hs : π x ∈ (C q).chart.source := hρ q (subset_closure hw)
  have hx : (show H.outside from x) ∈ range (D q).saturatedMap := by
    rw [(C q).saturatedMap_range]
    exact hs
  obtain ⟨a,ha⟩ := hx
  have hxV := congrArg Subtype.val ha
  change (D q).localAffineTime (H.flow.eval s x.val) = s + (D q).localAffineTime x.val
  rw [← hxV]
  exact (D q).localAffineTime_shift a s

end EMClassification

#print axioms EMClassification.affine_finsum_shift_of_sum_one
#print axioms EMClassification.ClassificationInput.actualGlobalAffineTime
