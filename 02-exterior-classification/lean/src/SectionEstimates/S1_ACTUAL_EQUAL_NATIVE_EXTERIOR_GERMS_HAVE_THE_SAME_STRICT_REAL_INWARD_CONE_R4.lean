import TOD4_TOD5_GRAPH_ACTUAL_BOUNDED_STATIONARY_HEIGHT_OWNS_ONE_COROTATING_STRIP_GRAPH_R2

open Set Filter Function Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actualS1_native_signed_function_has_its_true_directional_derivative
    (f : E→ℝ) (x v : E) (D : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ=>f (x+t•v)) (fderiv ℝ f x v) 0 := by
  have J : HasDerivAt (fun t : ℝ=>x+t•v) v 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have D' : DifferentiableAt ℝ f (x+(0:ℝ)•v) := by simpa only [zero_smul,add_zero] using D
  have L := D'.hasFDerivAt.comp_hasDerivAt 0 J
  rw [zero_smul,add_zero] at L
  exact L

set_option maxHeartbeats 2200000 in
/-- Two true native rooms reading the same exterior germ have
the same strict inward cone, even if at a corner they name the
incident faces differently. The proof takes all short rays
from a whole open cone of vectors and excludes a zero outgoing
differential using a small negative perturbation. -/
theorem actualS1_same_signed_exterior_germ_transfers_strict_inward_vectors
    {I J : Type*} [Finite I] [Finite J] (f : I→E→ℝ) (g : J→E→ℝ) (x v : E)
    (f0 : ∀ i,0≤f i x)
    (fD : ∀ i,DifferentiableAt ℝ (f i) x) (gD : ∀ j,DifferentiableAt ℝ (g j) x)
    (gNZ : ∀ j,g j x=0→fderiv ℝ (g j) x≠0)
    (eq : ∀ᶠ y in 𝓝 x,(∀ i,0<f i y)↔∀ j,0<g j y)
    (vin : ∀ i,f i x=0→0<fderiv ℝ (f i) x v) :
    ∀ j,g j x=0→0<fderiv ℝ (g j) x v := by
  have weak (w : E) (W : ∀ i,f i x=0→0<fderiv ℝ (f i) x w) (j : J) (Z : g j x=0) :
      0≤fderiv ℝ (g j) x w := by
    have fc : Continuous (fun t : ℝ=>x+t•w) := continuous_const.add (continuous_id.smul continuous_const)
    have fc0 : Tendsto (fun t : ℝ=>x+t•w) (𝓝[>] (0:ℝ)) (𝓝 x) := by
      have D := (fc.continuousAt (x:=(0:ℝ))).tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
      simpa only [zero_smul,add_zero] using D
    have fields : ∀ᶠ t in 𝓝[>] (0:ℝ),∀ i,0<f i (x+t•w) := by
      apply Filter.eventually_all.mpr
      intro i
      by_cases Z : f i x=0
      · have D := actualS1_native_signed_function_has_its_true_directional_derivative (f i) x w (fD i)
        exact (actualGraph_positive_true_vertical_root_has_oriented_one_sided_signs _
          0 _ (by simpa only [zero_smul,add_zero] using Z) (W i Z) D).2
      · have fp := lt_of_le_of_ne (f0 i) (Ne.symm Z)
        exact fc0.eventually ((fD i).continuousAt.tendsto.eventually (Ioi_mem_nhds fp))
    have G : ∀ᶠ t in 𝓝[>] (0:ℝ),0<g j (x+t•w) := by
      filter_upwards [fields,fc0.eventually eq] with t F E
      exact E.mp F j
    by_contra h
    have N : 0< -(fderiv ℝ (g j) x w) := neg_pos.mpr (lt_of_not_ge h)
    have D := (actualS1_native_signed_function_has_its_true_directional_derivative (g j) x w (gD j)).neg
    have E : -g j (x+(0:ℝ)•w)=0 := by rw [zero_smul,add_zero,Z,neg_zero]
    have G' : ∀ᶠ t in 𝓝[>] (0:ℝ),0< -g j (x+t•w) :=
      (actualGraph_positive_true_vertical_root_has_oriented_one_sided_signs
        (fun t : ℝ=>-g j (x+t•w)) 0 _ E N D).2
    obtain ⟨t,A,B⟩ := (G.and G').exists
    exact (not_lt_of_ge A.le) (neg_pos.mp B)
  intro j Z
  by_cases H : fderiv ℝ (g j) x v=0
  · let G := fderiv ℝ (g j) x
    have W : ∃ w : E,G w<0 := by
      by_contra all
      apply gNZ j Z
      apply ContinuousLinearMap.ext
      intro w
      have X : 0≤G w := le_of_not_gt (fun N=>all ⟨w,N⟩)
      have Y : 0≤G (-w) := le_of_not_gt (fun N=>all ⟨-w,N⟩)
      rw [map_neg] at Y
      exact le_antisymm (neg_nonneg.mp Y) X
    obtain ⟨w,W⟩ := W
    have p : ∀ᶠ t in 𝓝[>] (0:ℝ),∀ i,f i x=0→0<fderiv ℝ (f i) x (v+t•w) := by
      apply Filter.eventually_all.mpr
      intro i
      by_cases Z : f i x=0
      · have A : Continuous (fun t : ℝ=>v+t•w) := continuous_const.add (continuous_id.smul continuous_const)
        have T : Continuous (fun t : ℝ=>fderiv ℝ (f i) x (v+t•w)) :=
          (fderiv ℝ (f i) x).continuous.comp A
        have T' : Tendsto (fun t : ℝ=>fderiv ℝ (f i) x (v+t•w))
            (𝓝[>] (0:ℝ)) (𝓝 (fderiv ℝ (f i) x v)) := by
          have F := (T.continuousAt (x:=(0:ℝ))).tendsto.mono_left
            (show 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
          simpa only [zero_smul,add_zero] using F
        exact (T'.eventually (Ioi_mem_nhds (vin i Z))).mono (fun _ N _=>N)
      · exact Eventually.of_forall (fun _ Y=>(Z Y).elim)
    have L : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t := self_mem_nhdsWithin
    obtain ⟨t,V,T⟩ := (p.and L).exists
    have U := weak (v+t•w) V j Z
    change 0≤G (v+t•w) at U
    have J0 : G v=0 := H
    rw [map_add,map_smul,J0,zero_add,smul_eq_mul] at U
    exact (not_lt_of_ge U (mul_neg_of_pos_of_neg T W)).elim
  · exact lt_of_le_of_ne (weak v vin j Z) (Ne.symm H)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_native_signed_function_has_its_true_directional_derivative
#print axioms EMClassification.Tod4.actualS1_same_signed_exterior_germ_transfers_strict_inward_vectors
