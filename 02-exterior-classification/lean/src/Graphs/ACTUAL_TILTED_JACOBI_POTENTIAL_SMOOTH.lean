import TOD4_GRAPH_ACTUAL_TILTED_SAME_H_K_LAPSE_SMOOTH
import TOD4_GRAPH_ACTUAL_TRUE_NATIVE_H_K_RECHART
import TOD4_DEGENERATE_END_ACTUAL_NH_NATIVE_SCREEN_RICCI

/-! The actual restricted Killing-lapse equation has a smooth
potential on the same tilted graph. Its normal Ricci term is
differentiated in the original ambient coordinates, not in the
spatial coordinates or only on a sequence of points. -/
namespace EMClassification.Tod4
open Set Function Matrix
open EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
open scoped ContDiff BigOperators
noncomputable section

private theorem actualGraph_samePotential_smooth_fin_sum
    {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (O : Set X) (s : Finset I) (f : I→X→ℝ) (H : ∀ i∈s,ContDiffOn ℝ ∞ (f i) O) :
    ContDiffOn ℝ ∞ (fun y=>∑ i∈s,f i y) O := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:ℝ)))
  | insert i s I K =>
    simp only [Finset.sum_insert I]
    exact (H i (Finset.mem_insert_self _ _)).add
      (K (fun j J=>H j (Finset.mem_insert_of_mem J)))

theorem actualGraph_native_written_ambient_Ricci_slots_smooth
    (G : Cov2) (U : Set SpaceTimeModel) (Uo : IsOpen U)
    (g : ∀ i k,ContDiffOn ℝ ∞ (fun z=>G z i k) U) (det : ∀ z∈U,(G z).det≠0)
    (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>ricci G z i j) U := by
  let γ := fun k i j z=>christoffel G z k i j
  have E (k i j : Ix4) : ContDiffOn ℝ ∞ (γ k i j) U :=
    actual_chartWrittenChristoffel_smooth G U Uo g det k i j
  simp only [actualNH_true_ricci_derivatives_and_products,actualNHTrueRicciDerivativeTrace,
    actualNHConnectionRicciProducts]
  apply ContDiffOn.add
  · apply ContDiffOn.sub
    · exact actualGraph_samePotential_smooth_fin_sum U Finset.univ _ (fun k _=>
        actual_chartPartial_smoothCoefficients _ U Uo (E k i j) k)
    · exact actualGraph_samePotential_smooth_fin_sum U Finset.univ _ (fun k _=>
        actual_chartPartial_smoothCoefficients _ U Uo (E k i k) j)
  · apply actualGraph_samePotential_smooth_fin_sum
    intro k _
    apply actualGraph_samePotential_smooth_fin_sum
    intro l _
    exact ((E k k l).mul (E l i j)).sub ((E k j l).mul (E l i k))

theorem actualGraph_same_tilted_restricted_Killing_potential_smooth
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (U : Set SpaceTimeModel) (O : Set SpaceModel)
    (Uo : IsOpen U) (Oo : IsOpen O) (J : MapsTo j O U)
    (g : ∀ i k,ContDiffOn ℝ ∞ (fun z=>G z i k) U) (det : ∀ z∈U,(G z).det≠0)
    (jc : ContDiffOn ℝ ∞ j O) (nc : ContDiffOn ℝ ∞ n O)
    (hdet : ∀ x∈O,(actualGraphImmersionNativeH G j x).det≠0) :
    ContDiffOn ℝ ∞ (actualGraphRestrictedKillingPotential G j n) O := by
  let h := actualGraphImmersionNativeH G j
  let K := actualGraphImmersionNativeK G j n
  obtain ⟨hC,kC⟩ := actualGraph_same_ambient_induced_metric_and_shape_smooth G j n U O Uo Oo J g det jc nc
  have I (a b : Ix3) := actualMatrix_inverse_coefficient_contDiffOn O h hC hdet a b
  have S (a b : Ix3) : ContDiffOn ℝ ∞ (fun x=>((h x)⁻¹*K x) a b) O := by
    simp only [Matrix.mul_apply]
    exact actualGraph_samePotential_smooth_fin_sum O Finset.univ _
      (fun c _=>(I a c).mul (kC (endUnitAxis c) (endUnitAxis b)))
  have N (i : Ix4) : ContDiffOn ℝ ∞ (fun x=>(n x) i) O :=
    ((axisRead i).contDiff.contDiffOn).comp nc (fun _ _=>mem_univ _)
  have R (i k : Ix4) : ContDiffOn ℝ ∞ (fun x=>ricci G (j x) i k) O :=
    (actualGraph_native_written_ambient_Ricci_slots_smooth G U Uo g det i k).comp jc J
  unfold actualGraphRestrictedKillingPotential actualGraphShapeSquare actualGraphSameNormalRicci
  apply ContDiffOn.add
  · simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    exact actualGraph_samePotential_smooth_fin_sum O Finset.univ _ (fun a _=>
      actualGraph_samePotential_smooth_fin_sum O Finset.univ _ (fun b _=>(S a b).mul (S b a)))
  · exact actualGraph_samePotential_smooth_fin_sum O Finset.univ _ (fun i _=>
      actualGraph_samePotential_smooth_fin_sum O Finset.univ _ (fun k _=>((N i).mul (R i k)).mul (N k)))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_native_written_ambient_Ricci_slots_smooth
#print axioms EMClassification.Tod4.actualGraph_same_tilted_restricted_Killing_potential_smooth