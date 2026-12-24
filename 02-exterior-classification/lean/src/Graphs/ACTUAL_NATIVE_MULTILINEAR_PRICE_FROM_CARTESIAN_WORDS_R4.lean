import TOD4_GRAPH_ACTUAL_REST_CARTESIAN_WORD_MULTILINEAR_JET_R3
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_PARAMETER_FINITE_SLOT_ITERATED_JETS_R2

open Set Filter Function
open scoped Topology BigOperators ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- A norm bound on one physical Cartesian tensor follows from bounds
on all its actual axis words. The factor 3^n comes only from the
same Euclidean three-frame expansion, not another normed chart. -/
theorem actualOuter_native_multilinear_norm_paid_by_cartesian_axis_slots
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (T : SpaceModel[×n]→L[ℝ]F) (K : ℝ) (K0 : 0≤K)
    (axis : ∀ a : Fin n→Ix3,‖T (fun j=>endUnitAxis (a j))‖≤K) :
    ‖T‖≤(3:ℝ)^n*K := by
  induction n with
  | zero =>
    apply ContinuousMultilinearMap.opNorm_le_bound (by simpa only [pow_zero,one_mul] using K0)
    intro v
    let a : Fin 0→Ix3 := Fin.elim0
    have e : v=(fun j=>endUnitAxis (a j)) := funext (fun j=>Fin.elim0 j)
    rw [e]
    simpa only [pow_zero,one_mul,Finset.univ_eq_empty,Finset.prod_empty,mul_one] using axis a
  | succ n IH =>
    let C : SpaceModel→L[ℝ](SpaceModel[×n]→L[ℝ]F) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1)=>SpaceModel) F) T
    have A (i : Ix3) :
        ‖C (endUnitAxis i)‖≤(3:ℝ)^n*K := by
      apply IH (C (endUnitAxis i))
      intro j
      have e : (fun k=>endUnitAxis ((Fin.cons i j : Fin (n+1)→Ix3) k))=
          Fin.cons (endUnitAxis i) (fun k=>endUnitAxis (j k)) := by
        ext k
        refine Fin.cases ?_ (fun u=>?_) k <;> simp only [Fin.cons_zero,Fin.cons_succ]
      have H := axis (Fin.cons i j)
      rw [e] at H
      exact H
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    have E : T v=C (v 0) (Fin.tail v) := by
      change T v=T (Fin.cons (v 0) (Fin.tail v))
      rw [Fin.cons_self_tail]
    rw [E,Fin.prod_univ_succ]
    have V : C (v 0) (Fin.tail v)=
        ∑ i : Ix3,(v 0) i • C (endUnitAxis i) (Fin.tail v) := by
      have J : v 0=∑ i : Ix3,(v 0) i • endUnitAxis i := (sum_smul_endUnitAxis (v 0)).symm
      conv_lhs => rw [J,map_sum]
      simp only [map_smul,_root_.sum_apply,_root_.smul_apply]
    rw [V]
    calc
      _≤∑ i : Ix3,‖(v 0) i • C (endUnitAxis i) (Fin.tail v)‖ := norm_sum_le _ _
      _≤∑ _ : Ix3,‖v 0‖*((3:ℝ)^n*K*(∏ j : Fin n,‖Fin.tail v j‖)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le (v 0) i)
          (((C (endUnitAxis i)).le_opNorm (Fin.tail v)).trans
            (mul_le_mul_of_nonneg_right (A i) (by positivity))) (norm_nonneg _) (norm_nonneg _)
      _=_ := by simp [pow_succ,Fin.tail]; ring

theorem actualOuter_native_iterated_jet_norm_from_original_cartesian_words
    (O : Set SpaceModel) (Oo : IsOpen O) (f : SpaceModel→ℝ)
    (F : ContDiffOn ℝ ∞ f O) (n : ℕ) (x : SpaceModel) (X : x∈O)
    (K : ℝ) (K0 : 0≤K)
    (price : ∀ I : List Ix3,I.length=n→
      |EMClassification.Tod3.RestHarmonic.restTrueCartesianIterated I f x|≤K) :
    ‖iteratedFDeriv ℝ n f x‖≤(3:ℝ)^n*K := by
  apply actualOuter_native_multilinear_norm_paid_by_cartesian_axis_slots n _ K K0
  intro a
  rw [actualOuter_actual_cartesian_word_reads_multilinear_jet O Oo f F n a x X,
    ←actualOuter_rest_original_cartesian_words_are_same_words,Real.norm_eq_abs]
  exact price (List.ofFn a) (List.length_ofFn)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_native_multilinear_norm_paid_by_cartesian_axis_slots
#print axioms EMClassification.Tod4.actualOuter_native_iterated_jet_norm_from_original_cartesian_words
