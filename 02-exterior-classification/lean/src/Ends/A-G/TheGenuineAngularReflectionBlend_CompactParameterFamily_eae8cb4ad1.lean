import TOD4_GRAPH_FACE_ACTUAL_GENERAL_FLAT_QUADRATIC_R2
import C30RSeatEndsOneCompactFamilyOfGenuineSpacetimeTensorsWhoseWholeNormalDefectVanishesOnTheZeroSectionHasOneArbitraryOrderRadialGainForEveryActualSpacetimeWord
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric TopologicalSpace Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
local notation "E" => SpaceTimeModel
theorem the_same_normal_angular_cutoff_costs_only_its_number_of_normal_derivatives_and_preserves_every_arbitrary_order_gain_of_the_whole_compact_physical_family
 (S:Set ℝ)(χ:E→ℝ)
 (proj:∀x,χ (actualFaceNormalProjection x)=χ x)(scale:∀r:ℝ,0<r→∀x,χ (r • x)=χ x)
 (cs:ContDiffOn ℝ ∞ χ actualFacePositiveNormalSet)
 (f:ℝ→E→ℝ)(O:Opens E)(K:Set E)(ko:K⊆O)
 (spatial:∀s∈S,ContDiffOn ℝ ∞ (f s) O)
 (prices:∀m:ℕ,∀I:List Ix4,∃B≥0,∀s∈S,∀z∈K,|actualFaceAxisWord actualFaceAmbientAxis I (f s) z|≤B*(actualGraphNormalRadius z)^m)
 (n:ℕ):
 ∀I:List Ix4,∃C≥0,∀s∈S,∀z∈K,0<actualGraphNormalRadius z→
 |actualFaceAxisWord actualFaceAmbientAxis I (fun w=>χ w*f s w) z|≤C*(actualGraphNormalRadius z)^n:=by
  classical
  let U:=O ⊓ actualFacePositiveNormalSet
  have hχ:ContDiffOn ℝ ∞ χ U:=cs.mono (fun _ hx=>hx.2)
  choose A A₀ HA using actualFaceGeneralAngularWord_uniform_radial_price χ proj scale cs
  choose B B₀ HB using prices
  let M := fun (p : List Ix4×List Ix4)=>A p.1*B (p.1.length+n) p.2
  have Mp (p : List Ix4×List Ix4) : 0≤M p := mul_nonneg (A₀ _) (B₀ _ _)
  have P₀ (P : List (List Ix4×List Ix4)) : 0≤(P.map M).sum := by
    induction P with
    | nil => simp
    | cons p t ih =>
      simp only [List.map_cons,List.sum_cons]
      exact add_nonneg (Mp p) ih
  intro I
  let P := actualFaceLeibnizSplits I
  refine ⟨(P.map M).sum,P₀ P,?_⟩
  intro s hs x hx hr
  have hf:ContDiffOn ℝ ∞ (f s) U:=(spatial s hs).mono (fun _ h=>h.1)
  let r := actualGraphNormalRadius x
  let J := fun (p : List Ix4×List Ix4) =>
    actualFaceGeneralAngularWord χ p.1 x*actualFaceAxisWord actualFaceAmbientAxis p.2 (f s) x
  have xU : x∈U := ⟨ko hx,hr⟩
  have read := actualFace_axisWord_true_Leibniz actualFaceAmbientAxis χ (f s) I U hχ hf xU
  have R (p : List Ix4×List Ix4) : |J p|≤M p*r^n := by
    unfold J
    rw [abs_mul]
    have D := mul_le_mul (HA p.1 x hr) (HB (p.1.length+n) p.2 s hs x hx) (abs_nonneg _)
      (div_nonneg (A₀ _) (pow_nonneg hr.le _))
    refine D.trans_eq ?_
    show (A p.1/r^p.1.length)*(B (p.1.length+n) p.2*r^(p.1.length+n))=M p*r^n
    unfold M
    rw [pow_add]
    have r₀ : r≠0 := hr.ne'
    field_simp [pow_ne_zero _ r₀]
  have S (T : List (List Ix4×List Ix4)) : |(T.map J).sum|≤(T.map M).sum*r^n := by
    induction T with
    | nil => simp
    | cons p T ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,add_mul]
      exact (abs_add_le _ _).trans (add_le_add (R p) ih)
  have q := S P
  change |(P.map J).sum|≤(P.map M).sum*r^n at q
  change |actualFaceAxisWord actualFaceAmbientAxis I (fun y=>χ y*f s y) x|
    ≤(P.map M).sum*r^n
  rw [read]
  exact q

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_normal_angular_cutoff_costs_only_its_number_of_normal_derivatives_and_preserves_every_arbitrary_order_gain_of_the_whole_compact_physical_family
