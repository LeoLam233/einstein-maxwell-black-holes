import CAUSAL_ACTUAL_COVER_ORDERED_PARAMETER_REACH
import CAUSAL_ACTUAL_ARRIVAL_LABEL_SUBDIVISION_R2
import CAUSAL_ACTUAL_ARRIVAL_LABEL_CONCAT_R2

open Set
namespace EMClassification

variable {M Y I : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace Y]

/-- Every old actual connector gives one compressed word for a fixed
finite family of open cores covering its projected compact diamond.
Each mesh edge is the true positive-parameter restriction of one
actual old lifted piece; transitivity merges only original reaches. -/
theorem actualCoverProjectedReach_compressedWord_of_diamond
    (g : MetricField M) (V : (x : M) → TVec x) (D : Set M) (p : Y → D)
    (hp : Continuous p) (K : Set D)
    (U : I → Set D) (hU : ∀ i, IsOpen (U i)) (hcU : K ⊆ ⋃ i, U i)
    {a b : Y} (h : ActualCoverProjectedReach g V D p a b)
    (hdiamond : ∀ r : D, CausalIn g V D (p a) r → CausalIn g V D r (p b) → r ∈ K) :
    ∃ l : List I, l.Nodup ∧
      ActualLabelledReach (ActualCoverProjectedReach g V D p) (fun i => p ⁻¹' U i) a l b := by
  let J := ActualCoverProjectedReach g V D p
  let P (y z : Y) := ActualCoverProjectedPiece g V D p y z ∧ J a y ∧ J z b
  have hdecorate {z : Y} (hz : J a z) (hzb : J z b) : Relation.ReflTransGen P a z := by
    change Relation.ReflTransGen (ActualCoverProjectedPiece g V D p) a z at hz
    induction hz with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z hay hyz ih =>
      have hyb : J y b := (Relation.ReflTransGen.single hyz).trans hzb
      exact (ih hyb).tail ⟨hyz,hay,hzb⟩
  have htrans : ∀ ⦃ i j k : Y ⦄, J i j → J j k → J i k := by
    intro i j k h1 h2
    exact h1.trans h2
  refine actualArrival_compressPhysicalChain (J := J) (P := P)
    (fun _ => Relation.ReflTransGen.refl) htrans ?_
    (hdecorate h Relation.ReflTransGen.refl)
  intro y z hpz
  obtain ⟨⟨c,d,h0,h1,hd,he,hc,hv⟩,hay,hzb⟩ := hpz
  let E := Icc (0 : ℝ) 1
  let dE : E → Y := E.domRestrict d
  have hdE : Continuous dE := continuousOn_iff_continuous_domRestrict.mp hd
  have h0E : (0 : ℝ) ∈ E := ⟨le_rfl,zero_le_one⟩
  have h1E : (1 : ℝ) ∈ E := ⟨zero_le_one,le_rfl⟩
  have hJ (r s : E) (hrs : r.val ≤ s.val) : J (dE r) (dE s) :=
    actualCoverProjectedReach_orderedParameters g V D p c d hd he hc hv r.property s.property hrs
  have hstation (r : E) : ∃ i, dE r ∈ p ⁻¹' U i := by
    have hL := hJ ⟨0,h0E⟩ r r.property.1
    have hR := hJ r ⟨1,h1E⟩ r.property.2
    change J (d 0) (dE r) at hL
    change J (dE r) (d 1) at hR
    rw [h0] at hL
    rw [h1] at hR
    have hu : p (dE r) ∈ ⋃ i,U i := hcU (hdiamond _
      (actualCoverProjectedReach_forget g V D p (hay.trans hL))
      (actualCoverProjectedReach_forget g V D p (hR.trans hzb)))
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hu
    exact ⟨i,hi⟩
  obtain ⟨l,hl⟩ := actualArrival_labelPath J (fun i => p ⁻¹' U i)
    (fun i => (hU i).preimage hp) dE hdE hstation hJ
  change ActualLabelledReach J (fun i => p ⁻¹' U i) (d 0) l (d 1) at hl
  rw [h0,h1] at hl
  exact ⟨l,hl⟩

end EMClassification

#print axioms EMClassification.actualCoverProjectedReach_compressedWord_of_diamond
