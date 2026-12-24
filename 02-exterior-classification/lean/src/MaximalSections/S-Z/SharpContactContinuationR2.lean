import C30RTod5OneNativeSharpFamily
import C30RLead14TrueStationaryLimitGlueR2
import TOD4_TOD5_GRAPH_ACTUAL_THE_ORIGINAL_STATIONARY_DIAGONAL_IS_AN_EXACT_NORMALIZED_ZERO_ON_THE_SAME_FILLED_PHYSICAL_ATLAS_R4
import Mathlib.Topology.Sequences

namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory Topology
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

/-- Exact continued quantity L²(m²−N²), using the pressure of the
actual graph in the same spatial atlas and fixed original clock.
There is no freely specified lapse family. -/
def c30rTod5NativeSharpContactGap
    {A : ActualSpatialMetricAtlas B} (F : C30RTod5ActualSameFillingSharpFamily A)
    (L : ℝ→B→ℝ) (s : ℝ) (u : B→ℝ) (x : B) : ℝ :=
  (1+s)^4/4 - (1-s^2)*(L s x)^((2:ℝ)/3) /
    actualFillingCenteredNativePressure A (F.nativeSharp s) 0 x (u∘(A.chart x).symm)

def C30RTod5ActualNormalizedSharpZero
    {A : ActualSpatialMetricAtlas B} (F : C30RTod5ActualSameFillingSharpFamily A)
    (x₀ : B) (s : ℝ) (u : B→ᵇℝ) : Prop :=
  ContMDiff CutModel RModel ∞ (u:B→ℝ) ∧ u x₀=0 ∧
    (F.nativeSharp s).pressureAdmissible 0 u ∧
    actualFillingCompactADMPhysicalResidual A (F.nativeSharp s) 0 u=0

/-- A continuous nonnegative true comparison gap cannot touch zero
inside its own connected closed comparison core if the same
local physical equation forces a zero germ, and the actual
comparison frontier has strict positivity. -/
theorem c30rTod5_positive_actual_comparison_boundary_and_interior_zero_germs_exclude_all_contact
    (K : Set B) (Kc : IsClosed K) (Kn : IsConnected K) (rim : (frontier K).Nonempty)
    (q : B→ℝ) (qC : ContinuousOn q K) (Q₀ : ∀ x∈K,0≤q x)
    (boundary : ∀ x∈frontier K,0<q x)
    (localZero : ∀ x∈interior K,q x=0→∀ᶠ y in 𝓝 x,q y=0) :
    ∀ x∈K,0<q x := by
  let I := {x : K|q x.val=0}
  have H : Continuous (fun x : K=>q x.val) := continuousOn_iff_continuous_domRestrict.mp qC
  have cI : IsClosed I := isClosed_eq H continuous_const
  have oI : IsOpen I := by
    apply isOpen_iff_mem_nhds.mpr
    intro x X
    have Kx : x.val∈interior K := by
      by_contra Hx
      have Bx : x.val∈frontier K := ⟨subset_closure x.property,Hx⟩
      exact (ne_of_gt (boundary x.val Bx)) X
    exact continuous_subtype_val.continuousAt.tendsto.eventually
      (localZero x.val Kx X)
  letI : PreconnectedSpace K := Subtype.preconnectedSpace Kn.2
  intro x X
  by_contra! nx
  have z : q x=0 := le_antisymm nx (Q₀ x X)
  have all : I=univ := (show IsClopen I from ⟨cI,oI⟩).eq_univ ⟨⟨x,X⟩,z⟩
  obtain ⟨y,Y⟩ := rim
  have yK : y∈K := by
    have b : y∈closure K := Y.1
    rwa [Kc.closure_eq] at b
  have i : (⟨y,yK⟩:K)∈I := all.symm ▸ mem_univ _
  exact (ne_of_gt (boundary y Y)) i

set_option maxHeartbeats 0 in
/-- On one single real sharp filling and fixed comparison spheres,
continue the same unprojected normalized graph equation from 1
to δ. The set followed pays the strict native contact gap at
every true point between the spheres. A limit graph must be
the same physical height, and the zero-germ argument excludes
loss of the inequality without an artificial endpoint bound. -/
theorem c30rTod5_one_actual_sharp_filling_continues_down_to_its_positive_parameter_cut
    {A : ActualSpatialMetricAtlas B} (F : C30RTod5ActualSameFillingSharpFamily A)
    (L : ℝ→B→ℝ) (x₀ : B) (δ : ℝ) (δ₁ : δ≤1)
    (K : Set B) (Kc : IsClosed K) (Kn : IsConnected K) (rim : (frontier K).Nonempty)
    (seed : ∃ u,C30RTod5ActualNormalizedSharpZero F x₀ 1 u ∧
      ∀ x∈K,0<c30rTod5NativeSharpContactGap F L 1 u x)
    (openStep : ∀ s u,C30RTod5ActualNormalizedSharpZero F x₀ s u→
      (∀ x∈K,0<c30rTod5NativeSharpContactGap F L s u x)→
      ∀ᶠ t in 𝓝 s,∃ v,C30RTod5ActualNormalizedSharpZero F x₀ t v ∧
        ∀ x∈K,0<c30rTod5NativeSharpContactGap F L t v x)
    (limits : ∀ (s : Icc δ 1) (t : ℕ→Icc δ 1) (u : ℕ→B→ᵇℝ),
      s.val<1 → Tendsto t atTop (𝓝 s) →
      (∀ n,C30RTod5ActualNormalizedSharpZero F x₀ (t n).val (u n) ∧
        ∀ x∈K,0<c30rTod5NativeSharpContactGap F L (t n).val (u n) x) →
      ∃ (v : B→ᵇℝ) (r : ℕ→ℕ),StrictMono r ∧ C30RTod5ActualNormalizedSharpZero F x₀ s.val v ∧
        ∀ x∈K,Tendsto (fun n=>c30rTod5NativeSharpContactGap F L (t (r n)).val (u (r n)) x)
          atTop (𝓝 (c30rTod5NativeSharpContactGap F L s.val v x)))
    (atLimit : ∀ (s : Icc δ 1) v,C30RTod5ActualNormalizedSharpZero F x₀ s.val v →
      let q := c30rTod5NativeSharpContactGap F L s.val v
      (∀ x∈K,0≤q x)→ ContinuousOn q K ∧ (∀ x∈frontier K,0<q x) ∧
        ∀ x∈interior K,q x=0→∀ᶠ y in 𝓝 x,q y=0) :
    ∀ s∈Icc δ 1,∃ v,C30RTod5ActualNormalizedSharpZero F x₀ s v ∧
      ∀ x∈K,0<c30rTod5NativeSharpContactGap F L s v x := by
  classical
  let P := Icc δ 1
  let S : Set P := {s|∃ u,C30RTod5ActualNormalizedSharpZero F x₀ s.val u ∧
    ∀ x∈K,0<c30rTod5NativeSharpContactGap F L s.val u x}
  have So : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro s Sx
    obtain ⟨u,uu,gp⟩ := Sx
    exact continuous_subtype_val.continuousAt.tendsto.eventually (openStep s.val u uu gp)
  have Sc : IsClosed S := by
    apply isClosed_of_closure_subset
    intro s Ss
    by_cases h : s.val=1
    · change ∃ u,C30RTod5ActualNormalizedSharpZero F x₀ s.val u ∧
        ∀ x∈K,0<c30rTod5NativeSharpContactGap F L s.val u x
      rw [h]
      exact seed
    · obtain ⟨t,ts,tL⟩ := mem_closure_iff_seq_limit.mp Ss
      have ht (n : ℕ) : ∃ u,C30RTod5ActualNormalizedSharpZero F x₀ (t n).val u ∧
        ∀ x∈K,0<c30rTod5NativeSharpContactGap F L (t n).val u x := ts n
      choose u U using ht
      obtain ⟨v,r,_,V,Q⟩ := limits s t u (lt_of_le_of_ne s.property.2 h) tL U
      have a (x : B) (X : x∈K) : 0≤c30rTod5NativeSharpContactGap F L s.val v x :=
        le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=(0:ℝ))) (Q x X)
          (Eventually.of_forall (fun n=>((U (r n)).2 x X).le))
      obtain ⟨C,bd,localZero⟩ := atLimit s v V a
      exact ⟨v,V,c30rTod5_positive_actual_comparison_boundary_and_interior_zero_germs_exclude_all_contact
        K Kc Kn rim _ C a bd localZero⟩
  letI : PreconnectedSpace P := Subtype.preconnectedSpace isPreconnected_Icc
  have s1 : (⟨1,δ₁,le_rfl⟩:P)∈S := seed
  have Su : S=univ := (show IsClopen S from ⟨Sc,So⟩).eq_univ ⟨_,s1⟩
  intro s h
  have sA : (⟨s,h⟩:P)∈S := Su.symm ▸ mem_univ _
  exact sA

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_actual_sharp_filling_continues_down_to_its_positive_parameter_cut
