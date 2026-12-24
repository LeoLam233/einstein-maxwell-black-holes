import TOD4_TOD5_S1_ACTUAL_THE_LARGER_TRUE_TEMPORAL_PRODUCT_READS_THE_SAME_COMPACT_LABELLED_VERTICAL_ON_ITS_ENTIRE_SHORT_CLOCK
import TOD4_TOD5_S1_ACTUAL_THE_SIGNED_ORIGINAL_VERTICAL_ON_THE_THICKENING_PAYS_ITS_OWN_RESTART_TRIANGLES_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X] [T2Space X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2100000 in
/-- Reanchor the original long vertical tube at *any* time of
a true physical product, not just its named center. Equality
comes by uniqueness on the full (possibly asymmetric) common
open time interval in the same source. This provides actual
chronological comparison of any two returned physical points. -/
theorem ClassificationInput.actualS1_true_native_product_restarts_its_original_long_vertical_from_any_own_physical_clock
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (πC : Continuous π)
    (τ : X→ℝ) (V : (y : M)→TVec y) (B : Set X) (b : ℝ) (b₀ : 0<b)
    (Φ : X×ℝ→X) (C : ContinuousOn Φ (B×ˢIcc (-b) b))
    (zero : ∀ x∈B,Φ (x,0)=x)
    (native : ∀ x∈B,∃ N : ActualS1PhysicalTemporalNativeRoom π τ V,
      ∀ t∈Ioo (-b) b,N.readsArc (fun s=>Φ (x,s)) t)
    (order : ∀ x∈B,∀ t∈Icc (-b) b,0<t→Chronological H.g H.timeDirection (π x) (π (Φ (x,t))))
    (P : ActualS1PhysicalTemporalNativeRoom π τ V) (c : ℝ→X) (l r : ℝ)
    (cC : ContinuousOn c (Ioo l r)) (cD : ∀ t∈Ioo l r,P.readsArc c t)
    (a d : ℝ) (A : a∈Ioo l r) (D : a+d∈Ioo l r) (dB : d∈Ioo (-b) b)
    (aB : c a∈B) :
    Φ (c a,d)=c (a+d) ∧
    (0<d→Chronological H.g H.timeDirection (π (c a)) (π (c (a+d)))) := by
  let I := Ioo (-b) b∩Ioo (l-a) (r-a)
  let J := Ioo l r
  let u : ℝ→X := fun s=>Φ (c a,s)
  let v : ℝ→X := fun s=>c (a+s)
  have Io : IsOpen I := isOpen_Ioo.inter isOpen_Ioo
  have Ic : IsPreconnected I := ((convex_Ioo _ _).inter (convex_Ioo _ _)).isPreconnected
  have I₀ : (0:ℝ)∈I := ⟨⟨neg_lt_zero.mpr b₀,b₀⟩,⟨by linarith only [A.1],by linarith only [A.2]⟩⟩
  have ID : d∈I := ⟨dB,⟨by linarith only [D.1],by linarith only [D.2]⟩⟩
  have sj (s : ℝ) (S : s∈I) : a+s∈J :=
    ⟨by linarith only [S.2.1],by linarith only [S.2.2]⟩
  obtain ⟨N,ND⟩ := native (c a) aB
  have uC : ContinuousOn u I := C.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ X=>⟨aB,Ioo_subset_Icc_self X.1⟩)
  have vC : ContinuousOn v I := cC.comp (continuous_const.add continuous_id).continuousOn sj
  have B₀ : u 0=v 0 := by change Φ (c a,0)=c (a+0); rw [add_zero,zero _ aB]
  have eq := actualS1_true_vertical_arcs_on_separated_source_are_unique_from_same_projection_inverse_ode_germ
    I Io Ic u v uC vC
  have germ (s : ℝ) (S : s∈I) (E : u s=v s) :
      ∃ e : OpenPartialHomeomorph X SpaceTimeModel,∃ Z : SpaceTimeModel→SpaceTimeModel,
        u s∈e.source∧ContDiffAt ℝ 1 Z (e (u s))∧
        ∀ᶠ w in 𝓝 s,u w∈e.source∧v w∈e.source∧
          HasDerivAt (e∘u) (Z (e (u w))) w∧HasDerivAt (e∘v) (Z (e (v w))) w := by
    obtain ⟨e,Z,Y,ZS,U,V₀⟩ :=
      H.actualS1_two_original_native_vertical_arcs_read_one_ode_germ_at_same_source
        π πC τ V N P (Ioo (-b) b) J isOpen_Ioo isOpen_Ioo u c cC ND cD s (a+s) S.1 (sj s S) E
    have add : Tendsto (fun w : ℝ=>a+w) (𝓝 s) (𝓝 (a+s)) :=
      (continuous_const.add continuous_id).continuousAt
    refine ⟨e,Z,Y,ZS,?_⟩
    filter_upwards [U,add.eventually V₀] with w X Y
    have H₁ : HasDerivAt (fun s : ℝ=>a+s) 1 w := (hasDerivAt_id w).const_add a
    refine ⟨X.1,Y.1,X.2,?_⟩
    simpa only [v,Function.comp_def,one_smul] using Y.2.scomp w H₁
  have E : Φ (c a,d)=c (a+d) := eq germ 0 I₀ B₀ ID
  exact ⟨E,fun T=>E ▸ order (c a) aB d (Ioo_subset_Icc_self dB) T⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_true_native_product_restarts_its_original_long_vertical_from_any_own_physical_clock

