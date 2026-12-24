import TOD4_S1_ACTUAL_CAUSAL_CURVE_STRICT_CONORMAL_CROSSING
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Coorientation of the true original spacelike slices is a local
physical comparison: both defining functions increase on the same
timelike vertical, and both vanish at the same original crossing. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

theorem actualS1_two_exact_original_crossing_functions_have_same_vertical_sign
    (f g : ℝ→ℝ) (a b s t : ℝ) (S : s∈Icc a b) (T : t∈Icc a b)
    (F : ContinuousOn f (Icc a b)) (G : ContinuousOn g (Icc a b))
    (Fp : ∀ x∈interior (Icc a b),0<deriv f x)
    (Gp : ∀ x∈interior (Icc a b),0<deriv g x)
    (f0 : f s=0) (g0 : g s=0) :
    ((f t<0↔t<s) ∧ (g t<0↔t<s)) ∧ ((0<f t↔s<t) ∧ (0<g t↔s<t)) := by
  have fM := strictMonoOn_of_deriv_pos (convex_Icc a b) F Fp
  have gM := strictMonoOn_of_deriv_pos (convex_Icc a b) G Gp
  constructor
  · exact ⟨by simpa only [f0] using (fM.lt_iff_lt T S),
      by simpa only [g0] using (gM.lt_iff_lt T S)⟩
  · exact ⟨by simpa only [f0] using (fM.lt_iff_lt S T),
      by simpa only [g0] using (gM.lt_iff_lt S T)⟩

theorem actualS1_two_exact_original_conormals_are_cooriented_on_the_same_chart
    {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph M (ℝ×Y)) (x : M) (X : x∈e.source)
    (f g : M→ℝ) (a b : ℝ) (V : Set Y) (Vo : IsOpen V) (XV : (e x).2∈V)
    (time : (e x).1∈Ioo a b) (s : Y→ℝ)
    (S : ∀ y∈V,s y∈Icc a b)
    (F : ∀ y∈V,ContinuousOn (fun t=>f (e.symm (t,y))) (Icc a b))
    (G : ∀ y∈V,ContinuousOn (fun t=>g (e.symm (t,y))) (Icc a b))
    (Fp : ∀ y∈V,∀ t∈interior (Icc a b),0<deriv (fun r=>f (e.symm (r,y))) t)
    (Gp : ∀ y∈V,∀ t∈interior (Icc a b),0<deriv (fun r=>g (e.symm (r,y))) t)
    (zero : ∀ y∈V,f (e.symm (s y,y))=0 ∧ g (e.symm (s y,y))=0) :
    ∀ᶠ y in 𝓝 x,(0<f y↔0<g y) := by
  have C := (e.continuousOn.continuousAt (e.open_source.mem_nhds X)).tendsto
  have E : IsOpen ((Ioo a b)×ˢ V) := isOpen_Ioo.prod Vo
  have EV : e x∈(Ioo a b)×ˢV := ⟨time,XV⟩
  filter_upwards [C.eventually (E.eventually_mem EV),e.open_source.eventually_mem X] with y Y U
  have A := actualS1_two_exact_original_crossing_functions_have_same_vertical_sign
    (fun t=>f (e.symm (t,(e y).2))) (fun t=>g (e.symm (t,(e y).2))) a b
    (s (e y).2) (e y).1 (S _ Y.2) ⟨Y.1.1.le,Y.1.2.le⟩
    (F _ Y.2) (G _ Y.2) (Fp _ Y.2) (Gp _ Y.2) (zero _ Y.2).1 (zero _ Y.2).2
  have eq : ((e y).1,(e y).2)=e y := Prod.eta _
  have res := A.2.1.trans A.2.2.symm
  change (0<f (e.symm ((e y).1,(e y).2))↔0<g (e.symm ((e y).1,(e y).2))) at res
  rwa [eq,e.left_inv U] at res

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualS1_two_exact_original_crossing_functions_have_same_vertical_sign
#print axioms EMClassification.Tod4.actualS1_two_exact_original_conormals_are_cooriented_on_the_same_chart
