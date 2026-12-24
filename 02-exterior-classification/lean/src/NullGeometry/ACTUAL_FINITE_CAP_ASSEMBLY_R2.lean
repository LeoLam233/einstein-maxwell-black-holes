import TOD6_ACTUAL_CUTOFF_FLUX_DEF
import NULL_AREA_ACTUAL_DISTRIBUTION_STATIONARY
import TOD6_ACTUAL_LABEL_REMOVE_PARTITION_R4
import TOD6_ACTUAL_AFFINE_LABEL_CAP_R2
import TOD6_LABEL_CELL_SUM_CAP
import TOD6_ACTUAL_DISTRIBUTION_PARTITION_R3

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Final finite sum: remove the physical spacetime cutoff
partition before integrating the complete open fibre. Its
upper bound is the genuine induced area of the entire sphere. -/
theorem actualNullAreaDistribution_finite_cap_of_local {ι : Type*} {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {t : ℝ} (hs : H.GoodSphere R) (a₀ : ActualEndUnitSphere)
    (a : ℕ → ActualEndUnitSphere) (C K : ℕ → Set ActualEndUnitSphere)
    (hCd : Pairwise (Disjoint on C)) (hCover : (⋃ n, C n) = univ)
    (hCell : ∀ n, MeasurableSet (C n) ∧ C n ⊆ K n ∧ IsCompact (K n) ∧
        K n ⊆ (extChartAt LabelPlaneModel (a n)).source)
    {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ)
    (hSupp : support φ ⊆ H.rayRegion R) (hRange : ∀ x, φ x ∈ Icc (0:ℝ) 1)
    (s : Finset ι) (w : ι → M → ℝ) (W : ι → Set M)
    (hw : ∀ i ∈ s, ContMDiff STModel 𝓘(ℝ) ∞ (w i) ∧ HasCompactSupport (w i))
    (hW : ∀ i ∈ s, MeasurableSet (W i)) (hWS : ∀ i ∈ s, support (w i) ⊆ W i)
    (hPart : ∀ x ∈ tsupport φ, ∑ i ∈ s, w i x = 1)
    (hLocal : ∀ i ∈ s, H.ActualCutoffFluxLabels hR x₀ t a C (W i) (w i) φ) :
    H.actualNullAreaDistribution (H.spherePast hR t) φ ∈
      Icc (0:ℝ) ((H.actualSphereArea hs a₀) univ).toReal := by
  classical
  let D := fun n => H.actualBeamBox_openCell (x₀:=x₀) hR t (a n) (C n) univ
  let Di := fun i n => H.actualBeamBox_openCell (x₀:=x₀) hR t (a n) (C n) (W i)
  let v := fun n => H.actualBeamBox_cutoffCost R t (a n) 1 φ
  let u := fun n => ∫ c in D n, v n c
  let f := fun i n => ∫ c in Di i n, H.actualBeamBox_cutoffCost R t (a n) (w i) φ c
  let P := H.spherePast hR t
  let r := fun i => ∫ q in P, H.actualNullAreaPartitionDivergence (w i) φ q ∂H.actualLorentzVolume
  have hRead (n : ℕ) : IntegrableOn (v n) (D n) ∧ u n = ∑ i ∈ s, f i n :=
    H.actualRay_label_remove_partition hs (a n) (hCell n).1 s w W hW hWS hPart
      (fun i hi => (hLocal i hi).1 n)
  have hS (i : ι) (hi : i ∈ s) : HasSum (f i) (r i) := (hLocal i hi).2
  have hUF : u = fun n => ∑ i ∈ s, f i n := funext fun n => (hRead n).2
  have hSum : HasSum u (∑ i ∈ s, r i) := by
    rw [hUF]
    have hf (s' : Finset ι) (hS' : ∀ i ∈ s', HasSum (f i) (r i)) :
        HasSum (fun n => ∑ i ∈ s', f i n) (∑ i ∈ s', r i) := by
      induction s' using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact hasSum_zero
      | @insert i s' hi ih =>
        simp only [Finset.sum_insert hi]
        exact (hS' i (Finset.mem_insert_self _ _)).add (ih fun j hj => hS' j (Finset.mem_insert_of_mem hj))
    exact hf s hS
  have hCap (n : ℕ) : u n ∈ Icc (0:ℝ) ((H.actualSphereArea hs a₀) (C n)).toReal :=
    H.actualRay_area_variation_affineLabelCap (x₀:=x₀) (hR:=hR) (t:=t) hs a₀ (a n)
      (hCell n).1 (hCell n).2.2.1 (hCell n).2.1 (hCell n).2.2.2 hφ hSupp hRange (hRead n).1
  let _ : IsFiniteMeasure (H.actualSphereArea hs a₀) := H.actualSphereArea_finite hs a₀
  have hTot := nullArea_labelCell_tsum_cap (H.actualSphereArea hs a₀) C (fun n => (hCell n).1)
    hCd hCover u hSum.summable hCap
  have hi : H.actualNullAreaDistribution P φ = ∑ i ∈ s, r i :=
    H.actualNullAreaDistribution_partition_fields s w hφ hw hPart P
  rw [hi,← hSum.tsum_eq]
  exact hTot

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaDistribution_finite_cap_of_local
