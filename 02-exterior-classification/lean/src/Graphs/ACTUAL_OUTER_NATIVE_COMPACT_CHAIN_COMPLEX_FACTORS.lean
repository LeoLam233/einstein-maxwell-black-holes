import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_ERNST_FIXED_COMPLEX_SMOOTH_CHAMBER
import Mathlib.Analysis.Calculus.ContDiff.Bounds

open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- A common compact parameter image and true joint finite jet bounds
on the original maps pay every fixed composite jet. This needs
an open room only around that compact image. -/
theorem actualOuter_native_compact_parameter_image_pays_true_composite_jets
    {J E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : J→E→V) (G : V→F) (U : Set E) (O K : Set V) (Uo : IsOpen U) (Oo : IsOpen O)
    (Kc : IsCompact K) (KO : K⊆O) (S : ContDiffOn ℝ ∞ G O)
    (PS : ∀ a,ContDiffOn ℝ ∞ (P a) U)
    (PV : ∀ a,MapsTo (P a) U K) (D : ℝ) (n : ℕ)
    (DJ : ∀ a,∀ x∈U,∀ j,1≤j→j≤n→‖iteratedFDeriv ℝ j (P a) x‖≤D^j) :
    ∃ C>0,∀ a,∀ x∈U,∀ k≤n,
      ‖iteratedFDeriv ℝ k (G∘P a) x‖≤k.factorial*C*D^k := by
  have bound (j : ℕ) : ∃ C≥0,∀ z∈K,‖iteratedFDeriv ℝ j G z‖≤C := by
    have L : ContinuousOn (iteratedFDeriv ℝ j G) O :=
      ContinuousOn.continuousOn_iteratedFDeriv S Oo (by simp)
    obtain ⟨C,CC⟩ := Kc.exists_bound_of_continuousOn (L.mono KO)
    exact ⟨max C 0,le_max_right _ _,fun z hz=>(CC z hz).trans (le_max_left _ _)⟩
  choose C C0 CJ using bound
  let B := 1+∑ j ∈ Finset.range (n+1),C j
  have B0 : 0<B := by
    dsimp only [B]
    have H : 0≤∑ j ∈ Finset.range (n+1),C j := Finset.sum_nonneg (fun j _=>C0 j)
    linarith only [H]
  have cap (k : ℕ) (K : k≤n) : C k≤B :=
    (Finset.single_le_sum (fun j _=>C0 j) (Finset.mem_range.mpr (Nat.lt_succ_of_le K))).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨B,B0,fun a x X j Jj=>?_⟩
  have V : MapsTo (P a) U O := fun y Y=>KO (PV a Y)
  have hP : ContDiffAt ℝ ∞ (P a) x := (PS a).contDiffAt (Uo.mem_nhds X)
  have hG : ContDiffAt ℝ ∞ G (P a x) := S.contDiffAt (Oo.mem_nhds (V X))
  have hC : ContDiffAt ℝ ∞ (G∘P a) x := hG.comp x hP
  have PA (l : ℕ) (L1 : 1≤l) (LJ : l≤j) :
      ‖iteratedFDerivWithin ℝ l (P a) U x‖≤D^l := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn (hP.of_le (by simp)) X]
    exact DJ a x X l L1 (LJ.trans Jj)
  have GA (l : ℕ) (L : l≤j) :
      ‖iteratedFDerivWithin ℝ l G O (P a x)‖≤B := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv Oo.uniqueDiffOn (hG.of_le (by simp)) (V X)]
    exact (CJ l (P a x) (PV a X)).trans (cap l (L.trans Jj))
  have proof := norm_iteratedFDerivWithin_comp_le S (PS a) (n:=j) (by simp)
    Oo.uniqueDiffOn Uo.uniqueDiffOn V X GA PA
  rwa [iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn (hC.of_le (by simp)) X] at proof

theorem actualOuter_actual_normalized_Ernst_factors_same_parameter_uniform_jets
    {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : J→E→ActualOuterErnstAnnularComplexData) (U : Set E) (Uo : IsOpen U)
    (B : ℝ) (B0 : 0≤B) (D : ℝ) (n : ℕ)
    (S : ∀ a,ContDiffOn ℝ ∞ (P a) U)
    (PV : ∀ a,MapsTo (P a) U (actualOuterErnstPhysicalParameterCompact B))
    (DJ : ∀ a,∀ x∈U,∀ j,1≤j→j≤n→‖iteratedFDeriv ℝ j (P a) x‖≤D^j) :
    ∃ C>0,∀ a,∀ x∈U,∀ k≤n,
      ‖iteratedFDeriv ℝ k (actualOuterAnnularErnstPressureFactors∘actualOuterAnnularErnstScalars∘P a) x‖≤
        k.factorial*C*D^k := by
  obtain ⟨O,Oo,KO,F⟩ := actualOuter_actual_normalized_Ernst_has_common_smooth_pressure_room B B0
  exact actualOuter_native_compact_parameter_image_pays_true_composite_jets
    P (actualOuterAnnularErnstPressureFactors∘actualOuterAnnularErnstScalars) U O _ Uo Oo
    (actualOuter_original_Ernst_pressure_parameter_room_is_compact B) KO F S PV D n DJ

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_native_compact_parameter_image_pays_true_composite_jets
#print axioms EMClassification.Tod4.actualOuter_actual_normalized_Ernst_factors_same_parameter_uniform_jets
